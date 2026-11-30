-- Prove2me | solution 1 for AtlasLightBending.parametric_bending
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-11-29T17:18:00.490695+00:00
-- url     : https://prove2.me/submissions/7b6dd746-d72b-4bab-a2a4-53933c1c8ade

import Definitions.hex_42.hex_0e.Def_AtlasLightBending_Ray
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc

section
open Filter Topology
open scoped ContDiff

namespace ExactVacuumAtlas

variable {n : ℕ}

theorem pd_eq_of_hasDerivAt {f : Pt n → ℝ} {x : Pt n} {i : Fin n} {d : ℝ}
    (h : HasDerivAt (fun u : ℝ => f (Function.update x i u)) d (x i)) : pd i f x = d :=
  h.deriv

theorem pd_const (c : ℝ) (i : Fin n) (x : Pt n) : pd i (fun _ => c) x = 0 := by
  simp [pd]

end ExactVacuumAtlas
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

/-- Squared spatial radius. -/
def rsq (x : Pt 4) : ℝ := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

theorem rad_eq (x : Pt 4) : rad x = Real.sqrt (rsq x) := rfl

/-- Diagonal coefficient of `h`: `2` on `00`, `2γ` on `ii`, `0` off the diagonal. -/
def hd (γ : ℝ) (i j : Fin 4) : ℝ := if i = j then (if i = 0 then 2 else 2 * γ) else 0

theorem hPert_eq (m γ : ℝ) (i j : Fin 4) : hPert m γ i j = fun x => hd γ i j * pot m x := by
  funext x; unfold hPert hd; split_ifs <;> ring

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Targets

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

/-- Parametric result: for every first-order ray the transverse equation is derived, `D_ξ(L)` is the integral and its
closed form (FTC), and `D_ξ(L) → 2(1+γ)m/b`. -/
def ParametricBending : Prop :=
  ∀ m γ b : ℝ, 0 < b →
    (∀ s : ℝ, HasDerivAt (fun t => t / (b * Real.sqrt (b ^ 2 + t ^ 2))) (b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) s) ∧
    (∀ L : ℝ, ∫ s in (-L)..L, b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 = 2 * L / (b * Real.sqrt (b ^ 2 + L ^ 2))) ∧
    ∀ ξ : ℝ → Pt 4, FirstOrderRay m γ b ξ →
      (∀ s : ℝ, acc ξ s 1 = -((1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3)) ∧
      (∀ L : ℝ, deflD ξ L = (1 + γ) * m * ∫ s in (-L)..L, b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) ∧
      (∀ L : ℝ, deflD ξ L = 2 * ((1 + γ) * m) * L / (b * Real.sqrt (b ^ 2 + L ^ 2))) ∧
      Tendsto (deflD ξ) atTop (𝓝 (2 * (1 + γ) * m / b))

end AtlasLightBending.Targets
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem pd_etaM (c k b : Fin 4) (y : Pt 4) : pd c (etaM k b) y = 0 := pd_const _ c y

theorem chr1_eq (m γ : ℝ) (a b c : Fin 4) (x : Pt 4) :
    chr1 m γ a b c x = (∑ k : Fin 4, eta 3 a k *
      (pd c (hPert m γ k b) x + pd b (hPert m γ k c) x - pd k (hPert m γ b c) x)) / 2 := by
  simp [chr1, chrVar, pd_etaM, etaM]

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

/-- Spatial coordinate `x^k` (`0` for the time index). -/
def sp (k : Fin 4) (x : Pt 4) : ℝ := if k = 0 then 0 else x k

/-- Spatial Kronecker delta (`0` if either index is the time index). -/
def dl (i k : Fin 4) : ℝ := if k = 0 then 0 else if k = i then 1 else 0

/-- Explicit gradient `∂_k U = -m x^k / r³` (`0` for `k = 0`). -/
noncomputable def gU (m : ℝ) (k : Fin 4) (x : Pt 4) : ℝ := -m * sp k x / rad x ^ 3

theorem rsq_eq_sp (x : Pt 4) : rsq x = sp 1 x ^ 2 + sp 2 x ^ 2 + sp 3 x ^ 2 := by
  simp [rsq, sp]

theorem hasDerivAt_upd (x : Pt 4) (i j : Fin 4) :
    HasDerivAt (fun u => Function.update x i u j) (if j = i then 1 else 0) (x i) := by
  have h := hasDerivAt_pi.1 (hasDerivAt_update x i (x i)) j
  simpa [Pi.single_apply] using h

theorem hasDerivAt_sp_slice (x : Pt 4) (i k : Fin 4) :
    HasDerivAt (fun u => sp k (Function.update x i u)) (dl i k) (x i) := by
  by_cases hk : k = 0
  · simp only [sp, dl, hk, ↓reduceIte]; exact hasDerivAt_const _ _
  · simp only [sp, dl, hk, ↓reduceIte]; exact hasDerivAt_upd x i k

theorem hasDerivAt_rsq_slice (x : Pt 4) (i : Fin 4) :
    HasDerivAt (fun u => rsq (Function.update x i u)) (2 * sp i x) (x i) := by
  have h := (((hasDerivAt_sp_slice x i 1).pow 2).add ((hasDerivAt_sp_slice x i 2).pow 2)).add
    ((hasDerivAt_sp_slice x i 3).pow 2)
  simp only [Function.update_eq_self] at h
  have e : (fun u => rsq (Function.update x i u)) =
      fun u => sp 1 (Function.update x i u) ^ 2 + sp 2 (Function.update x i u) ^ 2 +
        sp 3 (Function.update x i u) ^ 2 := by
    funext u; exact rsq_eq_sp _
  rw [e]
  apply h.congr_deriv
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> simp +decide [sp, dl]

theorem rsq_ne {x : Pt 4} (hx : x ∈ Omega) : rsq x ≠ 0 := by
  intro h0; have h1 : 0 < rad x := hx
  rw [rad_eq, h0, Real.sqrt_zero] at h1; exact lt_irrefl _ h1

theorem hasDerivAt_rad_slice {x : Pt 4} (hx : x ∈ Omega) (i : Fin 4) :
    HasDerivAt (fun u => rad (Function.update x i u)) (sp i x / rad x) (x i) := by
  have h := (hasDerivAt_rsq_slice x i).sqrt (by rw [Function.update_eq_self]; exact rsq_ne hx)
  rw [Function.update_eq_self] at h
  have hr : rad x ≠ 0 := ne_of_gt hx
  have h' : HasDerivAt (fun u => rad (Function.update x i u)) (2 * sp i x / (2 * rad x)) (x i) := h
  refine h'.congr_deriv ?_
  field_simp

theorem hasDerivAt_pot_slice (m : ℝ) {x : Pt 4} (hx : x ∈ Omega) (i : Fin 4) :
    HasDerivAt (fun u => pot m (Function.update x i u)) (gU m i x) (x i) := by
  have hr : rad x ≠ 0 := ne_of_gt hx
  have h := (hasDerivAt_const (x i) m).div (hasDerivAt_rad_slice hx i)
    (by simp only [Function.update_eq_self]; exact hr)
  simp only [Function.update_eq_self] at h
  have h' : HasDerivAt (fun u => pot m (Function.update x i u))
      ((0 * rad x - m * (sp i x / rad x)) / rad x ^ 2) (x i) := h
  refine h'.congr_deriv ?_
  unfold gU; field_simp; ring

theorem pd_pot (m : ℝ) {x : Pt 4} (hx : x ∈ Omega) (k : Fin 4) : pd k (pot m) x = gU m k x :=
  pd_eq_of_hasDerivAt (hasDerivAt_pot_slice m hx k)

theorem pd_hPert (m γ : ℝ) (c k b : Fin 4) (y : Pt 4) :
    pd c (hPert m γ k b) y = hd γ k b * pd c (pot m) y := by
  rw [hPert_eq]; unfold pd; exact deriv_const_mul_field _

/-- `etaD a = η_aa`. -/
def etaD (a : Fin 4) : ℝ := if a = 0 then -1 else 1

theorem sum_eta (a : Fin 4) (F : Fin 4 → ℝ) : ∑ k : Fin 4, eta 3 a k * F k = etaD a * F a := by
  simp [eta, Matrix.diagonal_apply, etaD]

/-- Explicit `Γ⁽¹⁾` on `Ω`. -/
noncomputable def C1 (m γ : ℝ) (a b c : Fin 4) (y : Pt 4) : ℝ :=
  etaD a * (hd γ a b * gU m c y + hd γ a c * gU m b y - hd γ b c * gU m a y) / 2

theorem chr1_omega (m γ : ℝ) {y : Pt 4} (hy : y ∈ Omega) (a b c : Fin 4) :
    chr1 m γ a b c y = C1 m γ a b c y := by
  rw [chr1_eq]
  simp only [pd_hPert, pd_pot m hy]
  rw [sum_eta a (fun k => hd γ k b * gU m c y + hd γ k c * gU m b y - hd γ b c * gU m k y)]
  rfl

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

theorem rad_q0 (b s : ℝ) : rad (q0 b s) = Real.sqrt (b ^ 2 + s ^ 2) := by
  simp [rad, q0]

theorem q0_mem {b : ℝ} (hb : 0 < b) (s : ℝ) : q0 b s ∈ Omega := by
  show 0 < rad (q0 b s); rw [rad_q0]; exact Real.sqrt_pos.mpr (by positivity)

theorem differentiable_vel {ξ : ℝ → Pt 4} (hξ : ContDiff ℝ 2 ξ) (μ : Fin 4) :
    Differentiable ℝ fun t => vel ξ t μ := by
  have h : ContDiff ℝ (1 + 1) fun t => ξ t μ := by
    rw [one_add_one_eq_two]; exact contDiff_pi.1 hξ μ
  exact ((contDiff_succ_iff_deriv.1 h).2.2).differentiable one_ne_zero

theorem gU_q0 (m b s : ℝ) (k : Fin 4) :
    gU m k (q0 b s) = -m * sp k (q0 b s) / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 := by
  rw [gU, rad_q0]

theorem contraction (m γ : ℝ) {b : ℝ} (hb : 0 < b) (s : ℝ) :
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 0 α β (q0 b s) * kVec α * kVec β =
        2 * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 1 α β (q0 b s) * kVec α * kVec β =
        (1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 ∧
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 2 α β (q0 b s) * kVec α * kVec β = 0 ∧
    ∑ α : Fin 4, ∑ β : Fin 4, chr1 m γ 3 α β (q0 b s) * kVec α * kVec β =
        (1 - γ) * m * s / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 := by
  simp only [chr1_omega m γ (q0_mem hb s), C1, gU_q0]
  simp +decide only [Fin.sum_univ_four, etaD, hd, sp, q0, kVec, Fin.isValue, ↓reduceIte]
  simp only [show (![s, b, 0, s] : Pt 4) 0 = s by rfl,
    show (![s, b, 0, s] : Pt 4) 1 = b by rfl,
    show (![s, b, 0, s] : Pt 4) 2 = 0 by rfl,
    show (![s, b, 0, s] : Pt 4) 3 = s by rfl,
    show (![1, 0, 0, 1] : Pt 4) 0 = 1 by rfl,
    show (![1, 0, 0, 1] : Pt 4) 1 = 0 by rfl,
    show (![1, 0, 0, 1] : Pt 4) 2 = 0 by rfl,
    show (![1, 0, 0, 1] : Pt 4) 3 = 1 by rfl] 
  norm_num <;> repeat' apply And.intro
  all_goals ring

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

section rho

variable {b : ℝ} (hb : 0 < b)
include hb

theorem rho_pos (s : ℝ) : 0 < Real.sqrt (b ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)

theorem rho_sq (s : ℝ) : Real.sqrt (b ^ 2 + s ^ 2) ^ 2 = b ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)

theorem lt_rho (s : ℝ) : s < Real.sqrt (b ^ 2 + s ^ 2) ∧ -s < Real.sqrt (b ^ 2 + s ^ 2) := by
  have h1 := rho_pos hb s
  have h2 := rho_sq hb s
  constructor <;> nlinarith [sq_nonneg (s - Real.sqrt (b ^ 2 + s ^ 2)),
    sq_nonneg (s + Real.sqrt (b ^ 2 + s ^ 2)), mul_pos hb hb]

theorem hasDerivAt_rho (s : ℝ) :
    HasDerivAt (fun t => Real.sqrt (b ^ 2 + t ^ 2)) (s / Real.sqrt (b ^ 2 + s ^ 2)) s := by
  have h := ((hasDerivAt_pow 2 s).const_add (b ^ 2)).sqrt (by positivity)
  refine h.congr_deriv ?_
  have := rho_pos hb s
  field_simp; ring

theorem hasDerivAt_s_div_rho (s : ℝ) :
    HasDerivAt (fun t => t / Real.sqrt (b ^ 2 + t ^ 2)) (b ^ 2 / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) s := by
  have h := (hasDerivAt_id' s).div (hasDerivAt_rho hb s) (rho_pos hb s).ne'
  have h' : HasDerivAt (fun t => t / Real.sqrt (b ^ 2 + t ^ 2))
      ((1 * Real.sqrt (b ^ 2 + s ^ 2) - s * (s / Real.sqrt (b ^ 2 + s ^ 2))) /
        Real.sqrt (b ^ 2 + s ^ 2) ^ 2) s := h
  refine h'.congr_deriv ?_
  have h0 := rho_pos hb s
  have h2 := rho_sq hb s
  have hnum : 1 * Real.sqrt (b ^ 2 + s ^ 2) - s * (s / Real.sqrt (b ^ 2 + s ^ 2)) =
      b ^ 2 / Real.sqrt (b ^ 2 + s ^ 2) := by
    field_simp; nlinarith [h2]
  rw [hnum]; field_simp

end rho

section witness

variable (m γ : ℝ) {b : ℝ} (hb : 0 < b)
include hb

end witness

end AtlasLightBending.Proofs
end

section
open Filter Topology
open scoped ContDiff

namespace AtlasLightBending.Proofs

open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending

section calculus

variable {b : ℝ} (hb : 0 < b)
include hb

theorem hasDerivAt_Fb (s : ℝ) :
    HasDerivAt (fun t => t / (b * Real.sqrt (b ^ 2 + t ^ 2))) (b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) s := by
  have e : (fun t => t / (b * Real.sqrt (b ^ 2 + t ^ 2))) = fun t => t / Real.sqrt (b ^ 2 + t ^ 2) / b := by
    funext t; rw [div_div, mul_comm]
  rw [e]
  refine ((hasDerivAt_s_div_rho hb s).div_const b).congr_deriv ?_
  field_simp

theorem continuous_kernel : Continuous fun s : ℝ => b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 :=
  continuous_const.div ((continuous_const.add (continuous_pow 2)).sqrt.pow 3)
    fun s => pow_ne_zero 3 (rho_pos hb s).ne'

theorem integral_kernel (L : ℝ) :
    ∫ s in (-L)..L, b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 = 2 * L / (b * Real.sqrt (b ^ 2 + L ^ 2)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_Fb hb x)
    ((continuous_kernel hb).intervalIntegrable _ _)]
  rw [neg_sq]
  have := rho_pos hb L
  field_simp; ring

theorem transverse {m γ : ℝ} {ξ : ℝ → Pt 4} (hξ : FirstOrderRay m γ b ξ) (s : ℝ) :
    acc ξ s 1 = -((1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) := by
  have h := hξ.2.1 s 1
  rw [(contraction m γ hb s).2.1] at h
  linarith

theorem deflD_integral {m γ : ℝ} {ξ : ℝ → Pt 4} (hξ : FirstOrderRay m γ b ξ) (L : ℝ) :
    deflD ξ L = (1 + γ) * m * ∫ s in (-L)..L, b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 := by
  have hacc : (fun s => acc ξ s 1) = fun s => -((1 + γ) * m) * (b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) := by
    funext s; rw [transverse hb hξ s]; ring
  have hint : IntervalIntegrable (fun s => acc ξ s 1) MeasureTheory.volume (-L) L := by
    rw [hacc]; exact ((continuous_kernel hb).const_mul _).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => vel ξ t 1)
    (f' := fun s => acc ξ s 1)
    (fun x _ => (differentiable_vel hξ.1 1 x).hasDerivAt) hint
  rw [hacc, intervalIntegral.integral_const_mul] at hftc
  unfold deflD
  linarith

theorem deflD_closed {m γ : ℝ} {ξ : ℝ → Pt 4} (hξ : FirstOrderRay m γ b ξ) (L : ℝ) :
    deflD ξ L = 2 * ((1 + γ) * m) * L / (b * Real.sqrt (b ^ 2 + L ^ 2)) := by
  rw [deflD_integral hb hξ, integral_kernel hb]; ring

theorem tail_bound {m γ : ℝ} {ξ : ℝ → Pt 4} (hξ : FirstOrderRay m γ b ξ) {L : ℝ} (hL : 0 < L) :
    |2 * ((1 + γ) * m) / b - deflD ξ L| ≤ |(1 + γ) * m| * b / L ^ 2 := by
  have hρ : 0 < Real.sqrt (b ^ 2 + L ^ 2) := rho_pos hb L
  have hρL : L < Real.sqrt (b ^ 2 + L ^ 2) := (lt_rho hb L).1
  have h2 : Real.sqrt (b ^ 2 + L ^ 2) ^ 2 = b ^ 2 + L ^ 2 := rho_sq hb L
  rw [deflD_closed hb hξ]
  generalize hκ : (1 + γ) * m = κ
  generalize hρdef : Real.sqrt (b ^ 2 + L ^ 2) = ρ at hρ hρL h2 ⊢
  have hsub : ρ - L = b ^ 2 / (ρ + L) := by
    rw [eq_div_iff (by positivity)]; linear_combination h2
  have key : 2 * κ / b - 2 * κ * L / (b * ρ) = 2 * κ * b / (ρ * (ρ + L)) := by
    have e1 : 2 * κ / b - 2 * κ * L / (b * ρ) = 2 * κ * (ρ - L) / (b * ρ) := by
      field_simp
    rw [e1, hsub]; field_simp
  rw [key, abs_div, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos (by positivity : 0 < ρ * (ρ + L)),
    abs_two]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hk := abs_nonneg κ
  have hprod : 2 * L ^ 2 ≤ ρ * (ρ + L) := by nlinarith
  calc 2 * |κ| * b * L ^ 2 = |κ| * b * (2 * L ^ 2) := by ring
    _ ≤ |κ| * b * (ρ * (ρ + L)) := mul_le_mul_of_nonneg_left hprod (by positivity)

theorem tendsto_deflD {m γ : ℝ} {ξ : ℝ → Pt 4} (hξ : FirstOrderRay m γ b ξ) :
    Tendsto (deflD ξ) atTop (𝓝 (2 * (1 + γ) * m / b)) := by
  have hbound : Tendsto (fun L : ℝ => |(1 + γ) * m| * b / L ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have h0 : Tendsto (fun L => |deflD ξ L - 2 * (1 + γ) * m / b|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun L => abs_nonneg _) ?_ hbound
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [abs_sub_comm, show 2 * (1 + γ) * m / b = 2 * ((1 + γ) * m) / b by ring]
    exact tail_bound hb hξ hL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.norm_eq_abs] using h0

end calculus

end AtlasLightBending.Proofs
end

open Filter Topology
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.Variation AtlasLightBending
open AtlasLightBending.Proofs

theorem solution :
  ∀ m γ b : ℝ, 0 < b →
    (∀ s : ℝ, HasDerivAt (fun t => t / (b * Real.sqrt (b ^ 2 + t ^ 2))) (b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) s) ∧
    (∀ L : ℝ, ∫ s in (-L)..L, b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3 = 2 * L / (b * Real.sqrt (b ^ 2 + L ^ 2))) ∧
    ∀ ξ : ℝ → Pt 4, FirstOrderRay m γ b ξ →
      (∀ s : ℝ, acc ξ s 1 = -((1 + γ) * m * b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3)) ∧
      (∀ L : ℝ, deflD ξ L = (1 + γ) * m * ∫ s in (-L)..L, b / Real.sqrt (b ^ 2 + s ^ 2) ^ 3) ∧
      (∀ L : ℝ, deflD ξ L = 2 * ((1 + γ) * m) * L / (b * Real.sqrt (b ^ 2 + L ^ 2))) ∧
      Tendsto (deflD ξ) atTop (𝓝 (2 * (1 + γ) * m / b)) := by
  intro m γ b hb
  exact ⟨hasDerivAt_Fb hb, integral_kernel hb, fun ξ hξ =>
    ⟨transverse hb hξ, deflD_integral hb hξ, deflD_closed hb hξ, tendsto_deflD hb hξ⟩⟩
