-- Prove2me | Definitions.hex_fb.hex_c6.Def_GevreyGibbsSep_QLibAux
-- name    : GevreyGibbsSep_QLibAux
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:24:02.206577+00:00
-- url     : https://prove2.me/theorems/fbc6f690-4c28-5dab-a18c-b4468b389895
-- title:
--   Auxiliary lemmas for the quantum upper bound
-- statement:
--   Auxiliary results for assembling the quantum sampler.
--
--   1. Composition of per-copy unitaries over all copies, with its action on product states and its query count.
--   2. The least integer offset $\kappa^*$ with $Q_i+\kappa^*\ge0$ for all $i$, with its bounds. Amplitudes $a=\tfrac12\min(1,e^{-(Q+\kappa)})$ are exact, i.e. $\propto e^{-Q}$, for $\kappa\ge\kappa^*$.
--   3. Angle bounds for the amplification schedule.
--   4. A product bound: $(1/2)^R$ for $R$ rounds that each contain a copy succeeding with probability $\ge\tfrac12$.
--   5. Parameter choices $K_c,R,L$ with $K_c\le\log\alpha+3$, $R\le6\log(1/\varepsilon)$, $2^{L+2}\le24\sqrt\alpha$.
--   6. $|\mu(S)-\nu(S)|\le\mathrm{TV}(\mu,\nu)$.
--   7. The cost inequality $K_cR\,2^{L+2}\,d(n+1)K\le C_q\,F_8\,\log(\alpha d/\varepsilon)$ when $\rho d\le c_1$.
-- source:
--   arXiv:2608.24527, Provable Quantum-Classical Separation for Continuous Gibbs Sampling (STOC 2027 paper 68), Theorem 2 / Eq. (8): quantum upper bound via Grover-amplified rejection sampling; supporting library for the child theorem GevreyGibbsSep.quantum_upper_bound

import Definitions.hex_f6.hex_4b.Def_GevreyGibbsSep_QLibInfra
import Mathlib
import Definitions.hex_76.hex_06.Def_GevreyGibbsSep_tv
import Definitions.hex_d9.hex_19.Def_GevreyGibbsSep_F8

section
open MeasureTheory

namespace GevreyGibbsSep.QA

open GevreyGibbsSep.QI

variable {d : ℕ} {W₁ : Type} {C : ℕ}

noncomputable def globL (F : Fin C → (QH d W₁ ≃ₗᵢ[ℂ] QH d W₁)) (l : List (Fin C)) :
    QH d (Fin C → QReg d W₁) ≃ₗᵢ[ℂ] QH d (Fin C → QReg d W₁) :=
  l.foldl (fun U c => U.trans (QI.liftC c (F c))) (LinearIsometryEquiv.refl ℂ _)

theorem globL_append_one (F : Fin C → (QH d W₁ ≃ₗᵢ[ℂ] QH d W₁)) (l : List (Fin C)) (c : Fin C) :
    globL F (l ++ [c]) = (globL F l).trans (QI.liftC c (F c)) := by
  simp [globL, List.foldl_append]

theorem globL_apply (F : Fin C → (QH d W₁ ≃ₗᵢ[ℂ] QH d W₁)) (φ : Fin C → QH d W₁) :
    ∀ l : List (Fin C), l.Nodup →
      globL F l (prodAll φ) = prodAll (fun c => if c ∈ l then F c (φ c) else φ c) := by
  classical
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; simp [globL]
  | append_singleton l c ih =>
    intro hnd
    have hnd' : l.Nodup := (List.nodup_append.1 hnd).1
    have hc : c ∉ l := by
      intro h; have := List.nodup_append.1 hnd
      exact this.2.2 c h c (List.mem_singleton_self c) rfl
    rw [globL_append_one, LinearIsometryEquiv.trans_apply, ih hnd', liftC_prodAll]
    congr 1
    funext c'
    by_cases h : c' = c
    · subst h; simp [hc]
    · rw [Function.update_of_ne h]; simp [h]

theorem globL_full (F : Fin C → (QH d W₁ ≃ₗᵢ[ℂ] QH d W₁)) (φ : Fin C → QH d W₁) :
    globL F (List.finRange C) (prodAll φ) = prodAll (fun c => F c (φ c)) := by
  rw [globL_apply F φ _ (List.nodup_finRange C)]
  simp

theorem globL_realizes (F : Fin C → ((Fin d → ℝ) → ℝ) → (QH d W₁ ≃ₗᵢ[ℂ] QH d W₁))
    (n : Fin C → ℕ) (hF : ∀ c, Realizes (n c) (F c)) :
    ∀ l : List (Fin C), Realizes (W := Fin C → QReg d W₁) (l.map n).sum
      (fun E => globL (fun c => F c E) l) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact (Realizes.const (LinearIsometryEquiv.refl ℂ _)).congr (by simp) (fun E => rfl)
  | append_singleton l c ih =>
    exact (Realizes.comp ih ((hF c).liftC c)).congr (by simp)
      (fun E => (globL_append_one _ l c).symm)

end GevreyGibbsSep.QA
end

section
namespace GevreyGibbsSep.QA

open Real

theorem kappa_exists {ι : Type} [Fintype ι] (Q : ι → ℝ) : ∃ κ : ℕ, ∀ i, 0 ≤ Q i + κ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, |Q i|)
  refine ⟨n, fun i => ?_⟩
  have h1 : |Q i| ≤ ∑ i, |Q i| :=
    Finset.single_le_sum (f := fun i => |Q i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have := neg_abs_le (Q i); linarith

noncomputable def kstar {ι : Type} [Fintype ι] (Q : ι → ℝ) : ℕ :=
  Nat.find (kappa_exists Q)

theorem kstar_spec {ι : Type} [Fintype ι] (Q : ι → ℝ) (κ : ℕ) (hκ : kstar Q ≤ κ) (i : ι) :
    0 ≤ Q i + κ := by
  have := Nat.find_spec (kappa_exists Q) i
  have h2 : ((kstar Q : ℕ) : ℝ) ≤ κ := by exact_mod_cast hκ
  unfold kstar at h2; linarith

theorem kstar_upper {ι : Type} [Fintype ι] (Q : ι → ℝ) (B : ℝ) (hB : ∀ i, -Q i ≤ B) :
    (kstar Q : ℝ) ≤ max 0 B + 1 := by
  by_contra h
  push Not at h
  have hpos : 0 < kstar Q := by
    rcases Nat.eq_zero_or_pos (kstar Q) with h0 | h0
    · rw [h0] at h; simp at h; linarith [le_max_left 0 B]
    · exact h0
  have hmin := Nat.find_min (kappa_exists Q) (m := kstar Q - 1) (by unfold kstar at hpos ⊢; omega)
  push Not at hmin
  obtain ⟨i, hi⟩ := hmin
  have e : ((kstar Q - 1 : ℕ) : ℝ) = (kstar Q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [e] at hi
  have := hB i
  linarith [le_max_right 0 B]

theorem kstar_top {ι : Type} [Fintype ι] (Q : ι → ℝ) (Bup : ℝ) (hB0 : 0 ≤ Bup) (D : ℝ)
    (hup : ∀ i, Q i ≤ Bup) (hspread : ∀ i j, Q i - Q j ≤ D) (hD : Bup ≤ D) (i : ι) :
    Q i + kstar Q ≤ D + 1 := by
  rcases Nat.eq_zero_or_pos (kstar Q) with h0 | hpos
  · rw [h0]; simp; linarith [hup i]
  · have hmin := Nat.find_min (kappa_exists Q) (m := kstar Q - 1) (by unfold kstar at hpos ⊢; omega)
    push Not at hmin
    obtain ⟨j, hj⟩ := hmin
    have e : ((kstar Q - 1 : ℕ) : ℝ) = (kstar Q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [e] at hj
    have := hspread i j
    linarith

noncomputable def ampl (q κ : ℝ) : ℝ := (1 / 2) * min 1 (Real.exp (-(q + κ)))

theorem ampl_mem (q κ : ℝ) : 0 ≤ ampl q κ ∧ ampl q κ ≤ 1 / 2 := by
  unfold ampl
  constructor
  · have := Real.exp_pos (-(q + κ)); positivity
  · have := min_le_left 1 (Real.exp (-(q + κ))); linarith

theorem ampl_exact (q κ : ℝ) (h : 0 ≤ q + κ) : ampl q κ = (1 / 2) * Real.exp (-(q + κ)) := by
  unfold ampl
  rw [min_eq_right]
  exact Real.exp_le_one_iff.2 (by linarith)

theorem ampl_ratio {ι : Type} [Fintype ι] (Q : ι → ℝ) (κ : ℝ) (h : ∀ i, 0 ≤ Q i + κ) (i : ι) :
    ampl (Q i) κ / ∑ i', ampl (Q i') κ = Real.exp (-Q i) / ∑ i', Real.exp (-Q i') := by
  simp only [ampl_exact _ _ (h _)]
  have : ∀ x, (1 / 2 : ℝ) * Real.exp (-(x + κ)) = ((1 / 2) * Real.exp (-κ)) * Real.exp (-x) := by
    intro x; rw [mul_assoc, ← Real.exp_add]; ring_nf
  simp only [this, ← Finset.mul_sum]
  have : 0 < (1 / 2 : ℝ) * Real.exp (-κ) := by positivity
  rw [mul_div_mul_left _ _ this.ne']

theorem ampl_lower (q κ D : ℝ) (h0 : 0 ≤ q + κ) (hD : q + κ ≤ D) :
    (1 / 2) * Real.exp (-D) ≤ ampl q κ := by
  rw [ampl_exact _ _ h0]
  have := Real.exp_le_exp.2 (show -D ≤ -(q + κ) by linarith)
  linarith

theorem theta_bounds (p α η : ℝ) (hα : 1 ≤ α) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hp1 : 1 / (2 * Real.exp (1 + 2 * η) * α) ≤ p) (hp2 : p ≤ 1 / 2) (L : ℕ)
    (hL : 1 + 4 * Real.sqrt α ≤ 2 ^ (L + 1)) :
    0 < Real.arcsin (Real.sqrt p) ∧ Real.arcsin (Real.sqrt p) ≤ Real.pi / 4 ∧
      Real.pi / 4 ≤ (2 ^ (L + 1) - 1 : ℝ) * Real.arcsin (Real.sqrt p) := by
  have hpos : 0 < p := lt_of_lt_of_le (by positivity) hp1
  have hsq : 0 < Real.sqrt p := Real.sqrt_pos.2 hpos
  have hsq1 : Real.sqrt p ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  refine ⟨Real.arcsin_pos.2 hsq, ?_, ?_⟩
  · have : Real.sqrt p ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hp2
    have e : Real.sqrt (1 / 2) = Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, Real.sqrt_div' 1 (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_one]
      field_simp; rw [Real.sq_sqrt (by norm_num)]
    calc Real.arcsin (Real.sqrt p) ≤ Real.arcsin (Real.sin (Real.pi / 4)) :=
          Real.arcsin_le_arcsin (by rw [← e]; exact this)
      _ = Real.pi / 4 := Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  · have hge : Real.sqrt p ≤ Real.arcsin (Real.sqrt p) := by
      have := Real.sin_le (Real.arcsin_nonneg.2 hsq.le)
      rwa [Real.sin_arcsin (by linarith) hsq1] at this
    have hsa : 1 ≤ Real.sqrt α := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hα

    have he : Real.exp (1 + 2 * η) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
    have he2 : Real.exp 2 < 7.4 := by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h2]; norm_num at this; nlinarith [Real.exp_pos 1]
    have hpα : 1 / 14.8 ≤ p * α := by
      have hd : 0 < 2 * Real.exp (1 + 2 * η) * α := by positivity
      have := mul_le_mul_of_nonneg_right hp1 (show 0 ≤ α by linarith)
      have e3 : 1 / (2 * Real.exp (1 + 2 * η) * α) * α = 1 / (2 * Real.exp (1 + 2 * η)) := by
        field_simp
      rw [e3] at this
      have : 1 / 14.8 ≤ 1 / (2 * Real.exp (1 + 2 * η)) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
      linarith
    have hspa : 1 / 4 ≤ Real.sqrt p * Real.sqrt α := by
      rw [← Real.sqrt_mul hpos.le]
      rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
        rw [show (1/16 : ℝ) = (1/4)^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h4 : 4 * Real.sqrt α ≤ (2 ^ (L + 1) - 1 : ℝ) := by linarith
    have hA : 0 ≤ Real.arcsin (Real.sqrt p) := by linarith
    calc Real.pi / 4 ≤ 4 * (1 / 4) := by linarith
      _ ≤ 4 * (Real.sqrt p * Real.sqrt α) := by linarith
      _ = (4 * Real.sqrt α) * Real.sqrt p := by ring
      _ ≤ (2 ^ (L + 1) - 1 : ℝ) * Real.arcsin (Real.sqrt p) := by
          apply mul_le_mul h4 hge hsq.le (by linarith)

end GevreyGibbsSep.QA
end

section
namespace GevreyGibbsSep.QA

def idx {Kc R L : ℕ} (a : Fin Kc) (r : Fin R) (l : Fin (L + 1)) : Fin (Kc * (R * (L + 1))) :=
  finProdFinEquiv (a, finProdFinEquiv (r, l))

theorem idx_val {Kc R L : ℕ} (a : Fin Kc) (r : Fin R) (l : Fin (L + 1)) :
    (idx a r l).val = a.val * (R * (L + 1)) + (r.val * (L + 1) + l.val) := by
  simp [idx, finProdFinEquiv_apply_val]; ring

theorem prod_block_bound {Kc R L : ℕ} (P : Fin (Kc * (R * (L + 1))) → ℝ)
    (hP : ∀ c, 0 ≤ P c ∧ P c ≤ 1) (a : Fin Kc)
    (hblock : ∀ r : Fin R, ∃ l : Fin (L + 1), 1 / 2 ≤ P (idx a r l)) :
    ∏ c ∈ Finset.univ.filter (fun c : Fin (Kc * (R * (L + 1))) => c.val < (a.val + 1) * (R * (L + 1))),
      (1 - P c) ≤ (1 / 2 : ℝ) ^ R := by
  classical
  choose lsel hl using hblock
  set S := Finset.univ.filter (fun c : Fin (Kc * (R * (L + 1))) => c.val < (a.val + 1) * (R * (L + 1)))
  set T : Finset (Fin (Kc * (R * (L + 1)))) := Finset.univ.image (fun r : Fin R => idx a r (lsel r))
  have hTS : T ⊆ S := by
    intro c hc
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hc
    obtain ⟨r, rfl⟩ := hc
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, idx_val]
    have h1 := r.2; have h2 := (lsel r).2
    have : r.val * (L + 1) + (lsel r).val < R * (L + 1) := by nlinarith
    nlinarith
  have hinj : Function.Injective (fun r : Fin R => idx a r (lsel r)) := by
    intro r r' h
    have := congrArg (fun c => (finProdFinEquiv.symm c).2) h
    simp only [idx, Equiv.symm_apply_apply] at this
    have := congrArg (fun c => (finProdFinEquiv.symm c).1) this
    simpa using this
  calc ∏ c ∈ S, (1 - P c) ≤ ∏ c ∈ T, (1 - P c) := by
        rw [← Finset.prod_sdiff hTS]
        have h1 : ∏ c ∈ S \ T, (1 - P c) ≤ 1 :=
          Finset.prod_le_one (fun c _ => by linarith [(hP c).2]) (fun c _ => by linarith [(hP c).1])
        have h2 : 0 ≤ ∏ c ∈ T, (1 - P c) := Finset.prod_nonneg (fun c _ => by linarith [(hP c).2])
        nlinarith
    _ = ∏ r : Fin R, (1 - P (idx a r (lsel r))) := by
        rw [Finset.prod_image (fun x _ y _ h => hinj h)]
    _ ≤ ∏ _r : Fin R, (1 / 2 : ℝ) := by
        apply Finset.prod_le_prod
        · intro r _; linarith [(hP (idx a r (lsel r))).2]
        · intro r _; linarith [hl r]
    _ = (1 / 2 : ℝ) ^ R := by simp
end GevreyGibbsSep.QA
end

section
namespace GevreyGibbsSep.QA

open Real

noncomputable def Kc (α : ℝ) : ℕ := ⌈Real.log α⌉₊ + 2

theorem Kc_le (α : ℝ) (hα : 1 ≤ α) : (Kc α : ℝ) ≤ Real.log α + 3 := by
  unfold Kc
  have h0 : 0 ≤ Real.log α := Real.log_nonneg hα
  have := Nat.ceil_lt_add_one h0
  push_cast; linarith

noncomputable def Rr (ε : ℝ) : ℕ := ⌈Real.logb 2 (2 / ε)⌉₊

theorem Rr_le (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    (Rr ε : ℝ) ≤ 6 * Real.log (1 / ε) := by
  unfold Rr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : Real.log 2 ≤ Real.log (1 / ε) := by
    apply Real.log_le_log (by norm_num); rw [le_div_iff₀ hε]; linarith
  have hb : Real.logb 2 (2 / ε) = 1 + Real.log (1 / ε) / Real.log 2 := by
    rw [Real.logb, show (2:ℝ) / ε = 2 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    field_simp
  have h0 : 0 ≤ Real.logb 2 (2 / ε) := by
    rw [hb]; have : 0 ≤ Real.log (1/ε) / Real.log 2 := div_nonneg (by linarith) hlog2.le
    linarith
  have := Nat.ceil_lt_add_one h0
  have hlt : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hgt : 0.6 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have key : 2 + Real.log (1 / ε) / Real.log 2 ≤ 6 * Real.log (1 / ε) := by
    have h1 : Real.log (1 / ε) / Real.log 2 ≤ Real.log (1 / ε) / 0.6 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hgt.le
    have h2 : 2 ≤ 2 / 0.6 * Real.log (1 / ε) := by nlinarith
    have : Real.log (1 / ε) / 0.6 = 1 / 0.6 * Real.log (1 / ε) := by ring
    nlinarith
  rw [hb] at this ⊢; linarith

noncomputable def Ld (α : ℝ) : ℕ := Nat.find (show ∃ L : ℕ, 1 + 4 * Real.sqrt α ≤ 2 ^ (L + 1) from by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + 4 * Real.sqrt α) (show (1:ℝ) < 2 by norm_num)
  exact ⟨n, le_trans hn.le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))⟩)

theorem Ld_spec (α : ℝ) : 1 + 4 * Real.sqrt α ≤ 2 ^ (Ld α + 1) := by
  unfold Ld; exact Nat.find_spec (p := fun L : ℕ => 1 + 4 * Real.sqrt α ≤ (2:ℝ) ^ (L + 1)) _

theorem Ld_le (α : ℝ) (hα : 1 ≤ α) : (2 : ℝ) ^ (Ld α + 2) ≤ 24 * Real.sqrt α := by
  have hs : 1 ≤ Real.sqrt α := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hα
  rcases Nat.eq_zero_or_pos (Ld α) with h | h
  · rw [h]; norm_num; linarith
  · have hmin := Nat.find_min (show ∃ L : ℕ, 1 + 4 * Real.sqrt α ≤ (2:ℝ) ^ (L + 1) from ⟨_, Ld_spec α⟩)
      (m := Ld α - 1) (by unfold Ld at h ⊢; omega)
    push Not at hmin
    have e : Ld α - 1 + 1 = Ld α := by omega
    have : (2:ℝ) ^ (Ld α - 1 + 1) < 1 + 4 * Real.sqrt α := by
      unfold Ld at e ⊢; exact hmin
    rw [e] at this
    rw [pow_add]; nlinarith

end GevreyGibbsSep.QA
end

section
open MeasureTheory

namespace GevreyGibbsSep.QA

theorem abs_le_tv {d : ℕ} (μ ν : Measure (Torus d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set (Torus d)) (hS : MeasurableSet S) :
    |(μ S).toReal - (ν S).toReal| ≤ tv μ ν := by
  unfold tv
  have hb : ∀ A : Set (Torus d), |(μ A).toReal - (ν A).toReal| ≤ (μ Set.univ).toReal + (ν Set.univ).toReal := by
    intro A
    have h1 : (μ A).toReal ≤ (μ Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    have h2 : (ν A).toReal ≤ (ν Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := μ A), ENNReal.toReal_nonneg (a := ν A)]
  have hbdd : BddAbove (Set.range fun A : Set (Torus d) =>
      ⨆ (_ : MeasurableSet A), |(μ A).toReal - (ν A).toReal|) := by
    refine ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, ?_⟩
    rintro _ ⟨A, rfl⟩
    by_cases hA : MeasurableSet A
    · simp only [ciSup_pos hA]; exact hb A
    · simp only [hA, Real.iSup_of_isEmpty]; positivity
  refine le_trans ?_ (le_ciSup hbdd S)
  simp only [ciSup_pos hS, le_refl]

end GevreyGibbsSep.QA
end

section
namespace GevreyGibbsSep.QF

open Real

noncomputable def Cq (s c₁ Cn : ℝ) : ℝ :=
  6 * 24 * Cn * (1 + c₁) * (1 + Real.log 32) ^ s * (1 + 3 / Real.log 2) / Real.log 2

theorem Cq_pos (s c₁ Cn : ℝ) (hc₁ : 0 < c₁) (hCn : 0 < Cn) : 0 < Cq s c₁ Cn := by
  unfold Cq
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 < 1 + Real.log 32 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 32 by norm_num); linarith
  positivity

set_option maxHeartbeats 1000000 in
theorem cost_bound (s c₁ Cn : ℝ) (hs : 1 < s) (hc₁ : 0 < c₁) (hCn : 0 < Cn) (d : ℕ) (hd : 1 ≤ d)
    (α : ℝ) (hα : 1 ≤ α) (ρ : ℝ) (hρ : 0 < ρ) (hρd : ρ * d ≤ c₁) (ε : ℝ) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (nK : ℝ) (hnK0 : 0 ≤ nK)
    (hnK : nK ≤ Cn * (1 + 1 / ρ) * ((d : ℝ) * s + Real.log ((1 + 1 / ρ) / (ε / 16))) ^ s)
    (Kc R L : ℕ) (hKc : (Kc : ℝ) ≤ Real.log α + 3) (hR : (R : ℝ) ≤ 6 * Real.log (1 / ε))
    (hL : (2 : ℝ) ^ (L + 2) ≤ 24 * Real.sqrt α) :
    (Kc : ℝ) * R * 2 ^ (L + 2) * (d * nK)
      ≤ Cq s c₁ Cn * F8 d s α (1 / 2) ρ ε * Real.log (α * d / ε) ^ 1 := by
  set D : ℝ := (d : ℝ) with hDdef
  have hD1 : 1 ≤ D := by rw [hDdef]; exact_mod_cast hd
  have hD0 : 0 < D := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ := Real.log (1 / ε) with hℓ
  have hl2 : Real.log 2 ≤ ℓ := by
    rw [hℓ]; apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε]; linarith
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le hlog2 hl2
  set Lg := Real.log (α * D / ε) with hL'
  have hL2 : Real.log 2 ≤ Lg := by
    rw [hL']; apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hε]; have := one_le_mul_of_one_le_of_one_le hα hD1; linarith
  have hL0 : 0 < Lg := lt_of_lt_of_le hlog2 hL2
  have hlogα : Real.log α ≤ Lg := by
    rw [hL']; apply Real.log_le_log (by linarith)
    rw [le_div_iff₀ hε]
    have := mul_le_mul_of_nonneg_left (show ε ≤ D by linarith) (show (0:ℝ) ≤ α by linarith); linarith
  have hlogα0 : 0 ≤ Real.log α := Real.log_nonneg hα

  set B := D * s + Real.log (α * (1 + (1 / 2) / ρ) / ε) with hB
  have hlogB0 : 0 ≤ Real.log (α * (1 + (1 / 2) / ρ) / ε) := Real.log_nonneg (by
    rw [le_div_iff₀ hε]
    have : 1 ≤ 1 + (1/2)/ρ := by have : 0 < (1/2)/ρ := by positivity
                                 linarith
    have := one_le_mul_of_one_le_of_one_le hα this; linarith)
  have hB1 : 1 ≤ B := by
    rw [hB]; have := one_le_mul_of_one_le_of_one_le hD1 hs.le; linarith
  set B' := D * s + Real.log ((1 + 1 / ρ) / (ε / 16)) with hB'
  have hlog32 : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  have hB'B : B' ≤ (1 + Real.log 32) * B := by
    have e1 : Real.log ((1 + 1 / ρ) / (ε / 16)) ≤ Real.log 32 + Real.log (α * (1 + (1 / 2) / ρ) / ε) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 + 1 / ρ ≤ 2 * (1 + (1/2) / ρ) := by
        have : 2 * (1 + (1/2)/ρ) = 2 + 1/ρ := by ring
        rw [this]; linarith
      have : 32 * (α * (1 + 1 / 2 / ρ) / ε) * (ε / 16) = 2 * α * (1 + (1/2)/ρ) := by
        field_simp; ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hα (show (0:ℝ) ≤ 2 * (1 + (1/2)/ρ) by positivity)
      linarith
    rw [hB', hB]
    have hDs : 1 ≤ D * s := one_le_mul_of_one_le_of_one_le hD1 hs.le
    have h3 : 0 ≤ Real.log 32 * Real.log (α * (1 + (1 / 2) / ρ) / ε) := mul_nonneg hlog32 hlogB0
    have h4 : Real.log 32 ≤ Real.log 32 * (D * s) := le_mul_of_one_le_right hlog32 hDs
    linarith
  have hB'0 : 0 ≤ B' := by
    rw [hB']
    have : 0 ≤ Real.log ((1 + 1 / ρ) / (ε / 16)) := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]
      have : 0 < 1/ρ := by positivity
      linarith)
    have : 0 ≤ D * s := mul_nonneg hD0.le (by linarith)
    linarith
  have hB's : B' ^ s ≤ (1 + Real.log 32) ^ s * B ^ s := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow hB'0 hB'B (by linarith)

  have hdρ : D * (1 + 1 / ρ) ≤ (1 + c₁) * ((D + 1 / 2) / ρ) := by
    rw [mul_div_assoc', le_div_iff₀ hρ]
    have : D * (1 + 1 / ρ) * ρ = D * ρ + D := by field_simp
    rw [this]
    have : ρ * D ≤ c₁ := by rw [hDdef]; exact hρd
    have := le_mul_of_one_le_right hc₁.le hD1
    linarith

  have hKcL : (Kc : ℝ) ≤ (1 + 3 / Real.log 2) * Lg := by
    have : 3 ≤ 3 / Real.log 2 * Lg := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
    linarith
  have hRl : (R : ℝ) ≤ 6 / Real.log 2 * ℓ ^ 2 := by
    have : ℓ ≤ ℓ ^ 2 / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; have := mul_le_mul_of_nonneg_left hl2 hℓ0.le; linarith
    calc (R : ℝ) ≤ 6 * ℓ := hR
      _ ≤ 6 * (ℓ ^ 2 / Real.log 2) := by linarith
      _ = 6 / Real.log 2 * ℓ ^ 2 := by ring
  have hsqrt : Real.sqrt α ≤ Real.sqrt (α * D) := by
    apply Real.sqrt_le_sqrt; exact le_mul_of_one_le_right (by linarith) hD1

  have hF8 : Real.sqrt (α * D) * ((D + 1 / 2) / ρ * B ^ s) * ℓ ^ 2 ≤ F8 d s α (1 / 2) ρ ε := by
    have hF : F8 d s α (1 / 2) ρ ε = Real.sqrt (α * D) * (1 + ((D + 1 / 2) / ρ) * B ^ s) * ℓ ^ 2 := rfl
    rw [hF]
    gcongr
    linarith
  have hnK' : D * nK ≤ Cn * ((1 + c₁) * ((D + 1 / 2) / ρ)) * ((1 + Real.log 32) ^ s * B ^ s) := by
    calc D * nK ≤ D * (Cn * (1 + 1 / ρ) * B' ^ s) := mul_le_mul_of_nonneg_left hnK hD0.le
      _ = Cn * (D * (1 + 1 / ρ)) * B' ^ s := by ring
      _ ≤ Cn * ((1 + c₁) * ((D + 1 / 2) / ρ)) * ((1 + Real.log 32) ^ s * B ^ s) := by
          gcongr
  have hKc0 : (0 : ℝ) ≤ Kc := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  calc (Kc : ℝ) * R * 2 ^ (L + 2) * (D * nK)
      ≤ ((1 + 3 / Real.log 2) * Lg) * (6 / Real.log 2 * ℓ ^ 2) * (24 * Real.sqrt α) *
          (Cn * ((1 + c₁) * ((D + 1 / 2) / ρ)) * ((1 + Real.log 32) ^ s * B ^ s)) := by
        gcongr
    _ = Cq s c₁ Cn * (Real.sqrt α * ((D + 1 / 2) / ρ * B ^ s) * ℓ ^ 2) * Lg := by
        unfold Cq; field_simp
    _ ≤ Cq s c₁ Cn * (Real.sqrt (α * D) * ((D + 1 / 2) / ρ * B ^ s) * ℓ ^ 2) * Lg := by
        have := Cq_pos s c₁ Cn hc₁ hCn
        gcongr
    _ ≤ Cq s c₁ Cn * F8 d s α (1 / 2) ρ ε * Lg := by
        have := Cq_pos s c₁ Cn hc₁ hCn
        gcongr
    _ = Cq s c₁ Cn * F8 d s α (1 / 2) ρ ε * Real.log (α * d / ε) ^ 1 := by rw [pow_one]

end GevreyGibbsSep.QF
end


