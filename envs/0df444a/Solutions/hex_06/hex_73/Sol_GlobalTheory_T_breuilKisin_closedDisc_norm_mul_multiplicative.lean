-- Prove2me | solution 1 for GlobalTheory.T.breuilKisin_closedDisc_norm_mul_multiplicative
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:54:17.299527+00:00
-- url     : https://prove2.me/submissions/425e03e1-2028-413e-9963-59c531f85e4a

import Mathlib
import Definitions.hex_b8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinClosedDiscNormMulMultiplicative
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_74.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinClosedDiscNormMulMultiplicativeStatement
import Definitions.hex_30.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemBallOfGaugeLt
import Theorems.hex_00.hex_6f.Thm_GlobalTheory_BSP_DiscZero_dvd_of_norm_le
import Theorems.hex_33.hex_be.Thm_GlobalTheory_BSP_DiscZero_l_pos
import Theorems.hex_70.hex_76.Thm_GlobalTheory_BSP_DiscZero_mem_range_of_norm_lt
import Theorems.hex_ad.hex_ee.Thm_GlobalTheory_BSP_DiscZero_norm_alg_l_pow_mul_le
import Theorems.hex_25.hex_97.Thm_GlobalTheory_BSP_DiscZero_norm_alg_pow_mul
import Theorems.hex_8c.hex_c2.Thm_GlobalTheory_BSP_DiscZero_norm_mul_pre
import Theorems.hex_ba.hex_29.Thm_GlobalTheory_BSP_DiscZero_norm_ofPre_sub
import Theorems.hex_98.hex_79.Thm_GlobalTheory_BSP_DiscZero_norm_toDisc_unit
import Theorems.hex_54.hex_75.Thm_GlobalTheory_BSP_DiscZero_one_lt_l
import Theorems.hex_5d.hex_a3.Thm_GlobalTheory_BSP_GaussMul_exists_eq_sup
import Theorems.hex_78.hex_1b.Thm_GlobalTheory_BSP_GaussMul_norm_sum_lt_of_ultra
import Theorems.hex_7e.hex_f5.Thm_GlobalTheory_BSP_denseRange_ofPre
import Theorems.hex_58.hex_96.Thm_GlobalTheory_T_closedDiscGaugeCompletion_basic_properties
import Theorems.hex_24.hex_41.Thm_GlobalTheory_T_exists_gaussNorm_coeff_wittDisc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.GaussMul
open Filter
theorem gauss {D : Type} [NormedRing D] [IsUltrametricDist D] (hm : ∀ x y : D, ‖x * y‖ = ‖x‖ * ‖y‖) {ρ : ℝ}
    (hρ : 0 < ρ) (p q : ℕ → D) {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hp : ∀ n, ‖p n‖ * ρ ^ n ≤ P)
    (hq : ∀ n, ‖q n‖ * ρ ^ n ≤ Q) (hp0 : ∃ n, ‖p n‖ * ρ ^ n = P) (hq0 : ∃ n, ‖q n‖ * ρ ^ n = Q) :
    ∃ N, ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal N, p x.1 * q x.2‖ * ρ ^ N = P * Q := by
  classical
  set n₀ := Nat.find hp0
  set m₀ := Nat.find hq0
  have hn₀ : ‖p n₀‖ * ρ ^ n₀ = P := Nat.find_spec hp0
  have hm₀ : ‖q m₀‖ * ρ ^ m₀ = Q := Nat.find_spec hq0
  refine ⟨n₀ + m₀, ?_⟩
  have hρN : 0 < ρ ^ (n₀ + m₀) := pow_pos hρ _
  have hmem : (n₀, m₀) ∈ Finset.HasAntidiagonal.antidiagonal (n₀ + m₀) := by simp
  rw [← Finset.add_sum_erase _ _ hmem]
  have hdom : ‖p n₀ * q m₀‖ * ρ ^ (n₀ + m₀) = P * Q := by
    rw [hm, pow_add, ← hn₀, ← hm₀]; ring
  have hrest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (n₀ + m₀)).erase (n₀, m₀), p x.1 * q x.2‖ < P * Q / ρ ^ (n₀ + m₀) := by
    refine norm_sum_lt_of_ultra _ _ (div_pos (mul_pos hP hQ) hρN) fun x hx => ?_
    rw [lt_div_iff₀ hρN]
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have e : ‖p x.1 * q x.2‖ * ρ ^ (n₀ + m₀) = (‖p x.1‖ * ρ ^ x.1) * (‖q x.2‖ * ρ ^ x.2) := by
      rw [hm, ← hx, pow_add]; ring
    rw [e]
    have h1 : 0 ≤ ‖p x.1‖ * ρ ^ x.1 := by positivity
    have h2 : 0 ≤ ‖q x.2‖ * ρ ^ x.2 := by positivity
    by_cases h : x.1 < n₀
    · have hlt : ‖p x.1‖ * ρ ^ x.1 < P := lt_of_le_of_ne (hp _) (Nat.find_min hp0 h)
      calc (‖p x.1‖ * ρ ^ x.1) * (‖q x.2‖ * ρ ^ x.2) ≤ (‖p x.1‖ * ρ ^ x.1) * Q :=
            mul_le_mul_of_nonneg_left (hq _) h1
        _ < P * Q := mul_lt_mul_of_pos_right hlt hQ
    · have h' : x.2 < m₀ := by
        by_contra h''
        apply hne
        ext <;> simp <;> omega
      have hlt : ‖q x.2‖ * ρ ^ x.2 < Q := lt_of_le_of_ne (hq _) (Nat.find_min hq0 h')
      calc (‖p x.1‖ * ρ ^ x.1) * (‖q x.2‖ * ρ ^ x.2) ≤ P * (‖q x.2‖ * ρ ^ x.2) :=
            mul_le_mul_of_nonneg_right (hp _) h2
        _ < P * Q := mul_lt_mul_of_pos_left hlt hP
  have hdom' : ‖p n₀ * q m₀‖ = P * Q / ρ ^ (n₀ + m₀) := by
    rw [eq_div_iff hρN.ne', hdom]
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hdom']; exact hrest.ne'), hdom',
    max_eq_left hrest.le, div_mul_cancel₀ _ hρN.ne']
end GlobalTheory.BSP.GaussMul
end
end
section
noncomputable section
open scoped NNReal
namespace GlobalTheory.BSP
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
variable (l : ℕ) {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)
end GlobalTheory.BSP
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.DiscZero
variable {l : ℕ} [hl : Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l]
local notation "𝕎k" => WittVector l k
local notation "Pk" => PreDisc l (0 : WittVector l k) 1
local notation "Dk" => Disc l (0 : WittVector l k) 1
local notation "sI" => IsLocalization.Away.invSelf (S := PreDisc l (0 : WittVector l k) 1) (l : WittVector l k)
theorem exists_of_norm_le (x : Dk) (hx : ‖x‖ ≤ 1) : ∃ w : 𝕎k, x = toDisc l (0 : 𝕎k) 1 w := by
  have hε : ∀ j : ℕ, (0 : ℝ) < 1 / (2 * (l : ℝ) ^ j) := fun j => by have := l_pos (l := l); positivity
  choose y hy using fun j : ℕ => (denseRange_ofPre l (0 : 𝕎k) 1).exists_dist_lt x (hε j)
  simp only [dist_eq_norm] at hy
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.out.two_le
  have hεle : ∀ j : ℕ, 1 / (2 * (l : ℝ) ^ j) ≤ 1 / 2 := fun j => by
    have : (1 : ℝ) ≤ (l : ℝ) ^ j := one_le_pow₀ one_lt_l.le
    gcongr
    linarith
  have hbd : ∀ j, ‖y j‖ < l := fun j => by
    have h1 : ‖ofPre l (0 : 𝕎k) 1 (y j)‖ ≤ ‖x‖ + ‖x - ofPre l (0 : 𝕎k) 1 (y j)‖ := by
      have := norm_sub_le x (x - ofPre l (0 : 𝕎k) 1 (y j))
      rwa [sub_sub_cancel] at this
    rw [norm_ofPre] at h1
    have := hy j
    have := hεle j
    show gauge l (0 : 𝕎k) 1 (y j) < l
    linarith
  choose w hw using fun j => mem_range_of_norm_lt (y j) (hbd j)
  have hcau : ∀ {m n : ℕ}, m ≤ n → (l : 𝕎k) ^ m ∣ w m - w n := fun {m n} hmn => by
    refine dvd_of_norm_le _ m ?_
    have h1 : ‖ofPre l (0 : 𝕎k) 1 (y m) - ofPre l (0 : 𝕎k) 1 (y n)‖ ≤
        ‖x - ofPre l (0 : 𝕎k) 1 (y m)‖ + ‖x - ofPre l (0 : 𝕎k) 1 (y n)‖ := by
      have := norm_sub_le (x - ofPre l (0 : 𝕎k) 1 (y n)) (x - ofPre l (0 : 𝕎k) 1 (y m))
      rw [sub_sub_sub_cancel_left] at this
      linarith
    have e : y m - y n = algebraMap (𝕎k) (Pk) (w m - w n) := by rw [hw m, hw n, map_sub]
    rw [norm_ofPre_sub, e] at h1
    have h2 : 1 / (2 * (l : ℝ) ^ n) ≤ 1 / (2 * (l : ℝ) ^ m) :=
      one_div_le_one_div_of_le (mul_pos two_pos (pow_pos l_pos m))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_lt_l.le hmn) zero_le_two)
    have := hy m
    have := hy n
    have h3 : 1 / (2 * (l : ℝ) ^ m) + 1 / (2 * (l : ℝ) ^ m) = 1 / (l : ℝ) ^ m := by
      field_simp; ring
    linarith
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {(l : 𝕎k)}) w fun {m n} hmn => by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact hcau hmn
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hL
  refine ⟨L, ?_⟩
  have hb : ∀ n : ℕ, ‖toDisc l (0 : 𝕎k) 1 L - x‖ ≤ 2 * (1 / (l : ℝ)) ^ n := fun n => by
    obtain ⟨z, hz⟩ := hL n
    have h1 : ‖toDisc l (0 : 𝕎k) 1 L - x‖ ≤
        ‖toDisc l (0 : 𝕎k) 1 L - ofPre l (0 : 𝕎k) 1 (y n)‖ + ‖x - ofPre l (0 : 𝕎k) 1 (y n)‖ := by
      have := norm_sub_le (toDisc l (0 : 𝕎k) 1 L - ofPre l (0 : 𝕎k) 1 (y n)) (x - ofPre l (0 : 𝕎k) 1 (y n))
      rwa [sub_sub_sub_cancel_right] at this
    have h2 : ‖toDisc l (0 : 𝕎k) 1 L - ofPre l (0 : 𝕎k) 1 (y n)‖ ≤ 1 / (l : ℝ) ^ n := by
      rw [show toDisc l (0 : 𝕎k) 1 L = ofPre l (0 : 𝕎k) 1 (algebraMap (𝕎k) (Pk) L) from rfl,
        norm_ofPre_sub, norm_sub_rev, hw n, ← map_sub, hz]
      exact norm_alg_l_pow_mul_le z n
    have := hy n
    have := hεle n
    have h3 : 1 / (2 * (l : ℝ) ^ n) ≤ 1 / (l : ℝ) ^ n :=
      one_div_le_one_div_of_le (pow_pos l_pos n) (by linarith [pow_pos (l_pos (l := l)) n])
    rw [div_pow, one_pow]
    linarith
  by_contra hne
  have hpos : 0 < ‖toDisc l (0 : 𝕎k) 1 L - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hpos)
    ((div_lt_one (l_pos (l := l))).2 one_lt_l)
  linarith [hb n]
end GlobalTheory.BSP.DiscZero
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.DiscZero
variable {l : ℕ} [hl : Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l]
local notation "𝕎k" => WittVector l k
local notation "Pk" => PreDisc l (0 : WittVector l k) 1
local notation "Dk" => Disc l (0 : WittVector l k) 1
local notation "sI" => IsLocalization.Away.invSelf (S := PreDisc l (0 : WittVector l k) 1) (l : WittVector l k)
theorem norm_mul_disc (x y : Dk) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  refine (denseRange_ofPre l (0 : 𝕎k) 1).induction_on x
    (isClosed_eq (continuous_norm.comp (continuous_id.mul continuous_const))
      (continuous_norm.mul continuous_const)) fun a => ?_
  refine (denseRange_ofPre l (0 : 𝕎k) 1).induction_on y
    (isClosed_eq (continuous_norm.comp (continuous_const.mul continuous_id))
      (continuous_const.mul continuous_norm)) fun b => ?_
  rw [← map_mul, norm_ofPre, norm_ofPre, norm_ofPre]
  exact norm_mul_pre a b
end GlobalTheory.BSP.DiscZero
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.DiscZero
variable {l : ℕ} [hl : Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l]
local notation "𝕎k" => WittVector l k
local notation "Pk" => PreDisc l (0 : WittVector l k) 1
local notation "Dk" => Disc l (0 : WittVector l k) 1
local notation "sI" => IsLocalization.Away.invSelf (S := PreDisc l (0 : WittVector l k) 1) (l : WittVector l k)
theorem toDisc_injective : Function.Injective (toDisc l (0 : 𝕎k) 1) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => by_contra fun hw0 => ?_
  obtain ⟨m, v, rfl⟩ := WittVector.exists_eq_pow_p_mul' w hw0
  have h := (norm_ofPre l (0 : 𝕎k) 1 _).symm.trans (congrArg norm hw)
  rw [norm_zero] at h
  have h2 := norm_alg_pow_mul v m
  rw [norm_preDisc, h] at h2
  exact (one_div_pos.2 (pow_pos l_pos m)).ne h2
end GlobalTheory.BSP.DiscZero
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory.BSP.DiscZero
theorem GlobalTheory.BSP.disc_zero_one : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K),
    (∀ x y : Disc l (0 : Wq l bk.a) 1, ‖x * y‖ = ‖x‖ * ‖y‖) ∧
    (∀ x : Disc l (0 : Wq l bk.a) 1, ‖x‖ ≤ 1 → ∃ w, x = toDisc l (0 : Wq l bk.a) 1 w) ∧
    Function.Injective (toDisc l (0 : Wq l bk.a) 1) ∧
    ∀ w : Wq l bk.a, IsUnit w → ‖toDisc l (0 : Wq l bk.a) 1 w‖ = 1 := by
  intro l _ K bk
  exact ⟨norm_mul_disc, exists_of_norm_le, toDisc_injective, norm_toDisc_unit⟩
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.closedDiscGaugeCompletion_zero_one_properties : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), (∀ x y : Disc l (0 : Wq l bk.a) 1, ‖x * y‖ = ‖x‖ * ‖y‖) ∧ (∀ x : Disc l (0 : Wq l bk.a) 1, ‖x‖ ≤ 1 → ∃ w, x = toDisc l (0 : Wq l bk.a) 1 w) ∧ Function.Injective (toDisc l (0 : Wq l bk.a) 1) ∧ ∀ w : Wq l bk.a, IsUnit w → ‖toDisc l (0 : Wq l bk.a) 1 w‖ = 1 := by
  first | exact @GlobalTheory.BSP.disc_zero_one | exact GlobalTheory.BSP.disc_zero_one | (intros; apply GlobalTheory.BSP.disc_zero_one <;> assumption)
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.GaussMul
theorem norm_mul_disc (l : ℕ) [hl : Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (x y : bk.DS ρ) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  obtain ⟨a, ha1, ha2, ha3, ha4⟩ := GlobalTheory.T.exists_gaussNorm_coeff_wittDisc l K bk ρ hρ0 hρ1
  haveI : IsUltrametricDist (Disc l (0 : Wq l bk.a) 1) := (GlobalTheory.T.closedDiscGaugeCompletion_basic_properties l (Wq l bk.a) 0 1).1
  have hm0 := (GlobalTheory.T.closedDiscGaugeCompletion_zero_one_properties l K bk).1
  have hρ : (0 : ℝ) < ρ := NNReal.coe_pos.2 hρ0

  have step1 : ∀ s t : bk.S, ‖toDisc l (X : bk.S) ρ s * toDisc l (X : bk.S) ρ t‖ =
      ‖toDisc l (X : bk.S) ρ s‖ * ‖toDisc l (X : bk.S) ρ t‖ := by
    intro s t
    rcases eq_or_ne (toDisc l (X : bk.S) ρ s) 0 with hu | hu
    · simp [hu]
    rcases eq_or_ne (toDisc l (X : bk.S) ρ t) 0 with hv | hv
    · simp [hv]
    have hP : 0 < ‖toDisc l (X : bk.S) ρ s‖ := norm_pos_iff.2 hu
    have hQ : 0 < ‖toDisc l (X : bk.S) ρ t‖ := norm_pos_iff.2 hv
    obtain ⟨N, hN⟩ := gauss hm0 hρ (fun n => a n (toDisc l (X : bk.S) ρ s)) (fun n => a n (toDisc l (X : bk.S) ρ t))
      hP hQ (fun n => ha2 n _) (fun n => ha2 n _)
      (exists_eq_sup hP (fun n => ha2 n _) (ha3 _) (ha4 _)) (exists_eq_sup hQ (fun n => ha2 n _) (ha3 _) (ha4 _))
    have hconv : a N (toDisc l (X : bk.S) ρ s * toDisc l (X : bk.S) ρ t) =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N, a x.1 (toDisc l (X : bk.S) ρ s) * a x.2 (toDisc l (X : bk.S) ρ t) := by
      rw [← map_mul, ha1, coeff_mul, map_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [map_mul, ha1, ha1]
    refine le_antisymm (norm_mul_le _ _) ?_
    rw [← hN, ← hconv]
    exact ha2 N _

  have hlm := (GlobalTheory.T.closedDiscGaugeCompletion_basic_properties l bk.S (X : bk.S) ρ).2.1
  have hl0 : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.2 hl.out.pos
  have hlpow : ∀ (n : ℕ) (z : bk.DS ρ), ‖z * ((l : ℕ) : bk.DS ρ) ^ n‖ = ‖z‖ / (l : ℝ) ^ n := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ, ← mul_assoc, mul_comm _ ((l : ℕ) : bk.DS ρ), hlm, ih, pow_succ, div_div]
  have hpre : ∀ p : PreDisc l (X : bk.S) ρ, ∃ (n : ℕ) (s : bk.S),
      ofPre l (X : bk.S) ρ p * ((l : ℕ) : bk.DS ρ) ^ n = toDisc l (X : bk.S) ρ s := by
    intro p
    obtain ⟨n, s, h⟩ := IsLocalization.Away.surj ((l : ℕ) : bk.S) p
    refine ⟨n, s, ?_⟩
    have h' := congrArg (ofPre l (X : bk.S) ρ) h
    rw [map_mul, map_pow, map_natCast, map_natCast] at h'
    exact h'
  have step2 : ∀ p q : PreDisc l (X : bk.S) ρ, ‖ofPre l (X : bk.S) ρ p * ofPre l (X : bk.S) ρ q‖ =
      ‖ofPre l (X : bk.S) ρ p‖ * ‖ofPre l (X : bk.S) ρ q‖ := by
    intro p q
    obtain ⟨n, s, hs⟩ := hpre p
    obtain ⟨m, t, ht⟩ := hpre q
    have e : ofPre l (X : bk.S) ρ p * ofPre l (X : bk.S) ρ q * ((l : ℕ) : bk.DS ρ) ^ (n + m) =
        toDisc l (X : bk.S) ρ s * toDisc l (X : bk.S) ρ t := by
      rw [← hs, ← ht, pow_add]; ring
    have h1 := hlpow (n + m) (ofPre l (X : bk.S) ρ p * ofPre l (X : bk.S) ρ q)
    rw [e, step1, ← hs, ← ht, hlpow, hlpow, pow_add, div_mul_div_comm] at h1
    exact ((div_left_inj' (by positivity)).1 h1).symm
  exact (denseRange_ofPre l (X : bk.S) ρ).induction_on₂ (p := fun x y : bk.DS ρ => ‖x * y‖ = ‖x‖ * ‖y‖)
    (isClosed_eq (continuous_norm.comp (continuous_fst.mul continuous_snd))
      ((continuous_norm.comp continuous_fst).mul (continuous_norm.comp continuous_snd))) step2 x y
end GlobalTheory.BSP.GaussMul
end
end
section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.BSP.GaussMul
theorem norm_mul : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), 0 < ρ → ρ < 1 →
    ∀ x y : bk.DS ρ, ‖x * y‖ = ‖x‖ * ‖y‖ :=
  fun l _ K bk ρ h0 h1 x y => norm_mul_disc l K bk ρ h0 h1 x y
end GlobalTheory.BSP.GaussMul
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), 0 < ρ → ρ < 1 → ∀ x y : bk.DS ρ, ‖x * y‖ = ‖x‖ * ‖y‖ := by
  first | exact @GlobalTheory.BSP.GaussMul.norm_mul | exact GlobalTheory.BSP.GaussMul.norm_mul | (intros; apply GlobalTheory.BSP.GaussMul.norm_mul <;> assumption)
