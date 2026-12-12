-- Prove2me | solution 1 for VSPSqrt.theorem_6_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:58.964947+00:00
-- url     : https://prove2.me/submissions/2a87395a-935c-4994-b019-520e6d1b92c9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor
import Theorems.hex_34.hex_d3.Thm_VSPSqrt_lemma_6_1
import Theorems.hex_4e.hex_16.Thm_VSPSqrt_lemma_6_3

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Thm64Aux
open VSPSqrt

/-! ### The comparison polynomials -/

/-- `e_l(s) = (s - 2)^l / l!`. -/
noncomputable def e (l : ℕ) (s : ℝ) : ℝ := (s - 2) ^ l / l.factorial

lemma e_zero (s : ℝ) : e 0 s = 1 := by simp [e]

lemma e_succ_two (l : ℕ) : e (l + 1) 2 = 0 := by simp [e]

lemma e_nonneg (l : ℕ) {s : ℝ} (hs : 2 ≤ s) : 0 ≤ e l s := by
  unfold e; have : 0 ≤ s - 2 := by linarith
  positivity

lemma hasDerivAt_e (l : ℕ) (s : ℝ) : HasDerivAt (e (l + 1)) (e l s) s := by
  have h : HasDerivAt (fun t : ℝ => (t - 2) ^ (l + 1)) (((l + 1 : ℕ) : ℝ) * (s - 2) ^ l) s := by
    have h0 := (hasDerivAt_pow (l + 1) (s - 2)).comp s ((hasDerivAt_id' s).sub_const 2)
    refine h0.congr_deriv ?_
    simp
  have h2 := h.div_const ((l + 1).factorial : ℝ)
  have he : e (l + 1) = fun t => (t - 2) ^ (l + 1) / ((l + 1).factorial : ℝ) := rfl
  rw [he]
  refine h2.congr_deriv ?_
  unfold e
  rw [Nat.factorial_succ]; push_cast
  have : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  field_simp

/-- `B_m(s) = a ∑_{l<m} R^l e_l(s) + R^m e_m(s) S`. -/
noncomputable def Bd (R a S : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  a * ∑ l ∈ Finset.range m, R ^ l * e l s + R ^ m * e m s * S

lemma Bd_nonneg {R a S : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (hS : 0 ≤ S) (m : ℕ) {s : ℝ}
    (hs : 2 ≤ s) : 0 ≤ Bd R a S m s := by
  unfold Bd
  have := fun l => e_nonneg l hs
  have h1 : 0 ≤ ∑ l ∈ Finset.range m, R ^ l * e l s :=
    Finset.sum_nonneg fun l _ => mul_nonneg (pow_nonneg hR l) (this l)
  have h2 := this m
  positivity

lemma Bd_zero (R a S s : ℝ) : Bd R a S 0 s = S := by simp [Bd, e_zero]

lemma Bd_succ_two (R a S : ℝ) (m : ℕ) : Bd R a S (m + 1) 2 = a := by
  unfold Bd
  rw [Finset.sum_range_succ', e_succ_two]
  simp [e_succ_two, e_zero]

lemma hasDerivAt_Bd (R a S : ℝ) (m : ℕ) (s : ℝ) :
    HasDerivAt (Bd R a S (m + 1)) (R * Bd R a S m s) s := by
  have hfun : Bd R a S (m + 1) = fun t =>
      a * (∑ l ∈ Finset.range m, R ^ (l + 1) * e (l + 1) t + 1) +
        R ^ (m + 1) * e (m + 1) t * S := by
    funext t; unfold Bd; rw [Finset.sum_range_succ', e_zero]; simp
  rw [hfun]
  have hs : HasDerivAt (fun t => ∑ l ∈ Finset.range m, R ^ (l + 1) * e (l + 1) t)
      (∑ l ∈ Finset.range m, R ^ (l + 1) * e l s) s :=
    HasDerivAt.fun_sum fun l _ => (hasDerivAt_e l s).const_mul _
  have h := ((hs.add_const 1).const_mul a).add (((hasDerivAt_e m s).const_mul (R ^ (m + 1))).mul_const S)
  refine h.congr_deriv ?_
  unfold Bd
  have : ∑ l ∈ Finset.range m, R ^ (l + 1) * e l s = R * ∑ l ∈ Finset.range m, R ^ l * e l s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [this]; ring

/-! ### Moments of polynomial chaos are finite -/

variable {r : ℕ} {N : Fin r → ℕ}

instance isProbabilityMeasure_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance isGaussian_gaussVec (n : ℕ) : IsGaussian (gaussVec n) := by
  unfold gaussVec; infer_instance

instance isProbabilityMeasure_slotLaw : IsProbabilityMeasure (slotLaw N) := by
  unfold slotLaw; infer_instance

/-- Exponent monotonicity of `eLpNorm` on a probability space, without measurability. -/
lemma eLpNorm_mono_exponent_any {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (f : α → ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ eLpNorm f (ENNReal.ofReal q) μ := by
  obtain ⟨g, hgm, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq μ
    (fun x => ‖f x‖ₑ ^ p)
  set h : α → ℝ≥0∞ := fun x => g x ^ (1 / p) with hh
  have hhm : Measurable h := hgm.pow_const _
  have hhle : ∀ x, h x ≤ ‖f x‖ₑ := by
    intro x
    have := ENNReal.rpow_le_rpow (hgle x) (by positivity : (0 : ℝ) ≤ 1 / p)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at this
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hp.trans_le hpq
  have h1 : eLpNorm f (ENNReal.ofReal p) μ = eLpNorm h (ENNReal.ofReal p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, hgeq]
    congr 1
    refine lintegral_congr fun x => ?_
    simp only [hh, enorm_eq_self]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rw [h1]
  calc eLpNorm h (ENNReal.ofReal p) μ ≤ eLpNorm h (ENNReal.ofReal q) μ :=
        eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hpq) hhm.aestronglyMeasurable
    _ ≤ eLpNorm f (ENNReal.ofReal q) μ := eLpNorm_mono_enorm fun x => by
        rw [enorm_eq_self]; exact hhle x

lemma memLp_coord (n : ℕ) (i : Fin n) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun v : Vec n => v i) p (gaussVec n) :=
  IsGaussian.memLp_dual (gaussVec n) (EuclideanSpace.proj i) p hp

lemma memLp_evalT (A : Tensor ℝ r N) (q : ℝ) (hq : 0 ≤ q) :
    MemLp (evalT A) (ENNReal.ofReal q) (slotLaw N) := by
  classical
  set Q := ENNReal.ofReal q
  set P : ℝ≥0∞ := (r : ℝ≥0∞) * Q
  have hP : P ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top r) ENNReal.ofReal_ne_top
  have hcoord : ∀ (idx : (a : Fin r) → Fin (N a)) (a : Fin r),
      MemLp (fun x : (a : Fin r) → Vec (N a) => x a (idx a)) P (slotLaw N) := by
    intro idx a
    exact (memLp_coord (N a) (idx a) P hP).comp_measurePreserving
      (measurePreserving_eval (fun a => gaussVec (N a)) a)
  have hprod : ∀ idx : (a : Fin r) → Fin (N a),
      MemLp (fun x : (a : Fin r) → Vec (N a) => ∏ a, x a (idx a)) Q (slotLaw N) := by
    intro idx
    have h := MemLp.prod' (s := Finset.univ) (p := fun _ => P)
      (f := fun a (x : (a : Fin r) → Vec (N a)) => x a (idx a)) fun a _ => hcoord idx a
    refine h.mono_exponent ?_
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
    rw [show P = (r : ℝ≥0∞) * Q from rfl,
      ENNReal.mul_inv (a := (r : ℝ≥0∞)) (b := Q) (Or.inl hr0) (Or.inl (ENNReal.natCast_ne_top r)),
      ← mul_assoc, ENNReal.mul_inv_cancel hr0 (ENNReal.natCast_ne_top r), one_mul, inv_inv]
  unfold evalT
  exact memLp_finsetSum _ fun idx _ => (hprod idx).const_mul (A idx)

lemma partialSup_empty (A : Tensor ℝ r N) (G : (a : Fin r) → Vec (N a)) :
    partialSup A ∅ G = |evalT A G| := by
  unfold partialSup
  have : {t : ℝ | ∃ x : (a : Fin r) → Vec (N a), (∀ a ∈ (∅ : Finset (Fin r)), ‖x a‖ ≤ 1) ∧
      t = |evalT A (fun a => if a ∈ (∅ : Finset (Fin r)) then x a else G a)|} =
      {|evalT A G|} := by
    ext t
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, if_false, true_and,
      exists_const, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [this, csSup_singleton]

lemma maxPartTerm_nonneg (A : Tensor ℝ r N) (q : ℝ) (hq : 0 ≤ q) : 0 ≤ maxPartTerm A q := by
  unfold maxPartTerm
  refine Real.iSup_nonneg fun Q => mul_nonneg (by positivity) ?_
  unfold partNorm
  exact Real.sSup_nonneg fun t ⟨_, _, ht⟩ => ht ▸ norm_nonneg _

/-- The final numeric inequality `r^k C(r,k) (2r)^{2(r-k)} ≤ 16^r r^{r-1} k!` for
`k = ⌊r/2⌋ + 1`. -/
lemma numeric (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) ^ (r / 2 + 1) * (r.choose (r / 2 + 1) : ℝ) * ((2 * r : ℝ) ^ (r - (r / 2 + 1))) ^ 2 ≤
      16 ^ r * (r : ℝ) ^ (r - 1) * ((r / 2 + 1).factorial : ℝ) := by
  set k := r / 2 + 1 with hk
  have hkr : k ≤ r := by omega
  have h2k : r ≤ 2 * k := by omega
  have hrk : r - k + 1 ≤ k := by omega
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := by positivity
  -- `k^k ≤ e^k k! ≤ 3^k k!`
  have hkk : (k : ℝ) ^ k ≤ 3 ^ k * k.factorial := by
    have h := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    rw [div_le_iff₀ hf] at h
    have he : Real.exp k ≤ 3 ^ k := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le
        (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith) k
    calc (k : ℝ) ^ k ≤ Real.exp k * k.factorial := h
      _ ≤ 3 ^ k * k.factorial := by gcongr
  -- `r^{r-k+1} ≤ r^k ≤ (2k)^k`
  have hrpow : (r : ℝ) ^ (r - k + 1) ≤ 2 ^ k * (3 ^ k * k.factorial) := by
    calc (r : ℝ) ^ (r - k + 1) ≤ (r : ℝ) ^ k := pow_le_pow_right₀ hr1 hrk
      _ ≤ (2 * k : ℝ) ^ k := by gcongr; exact_mod_cast h2k
      _ = 2 ^ k * (k : ℝ) ^ k := by rw [mul_pow]
      _ ≤ 2 ^ k * (3 ^ k * k.factorial) := by gcongr
  have hchoose : (r.choose k : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.choose_le_two_pow r k
  have hexp : (r : ℝ) ^ k * ((2 * r : ℝ) ^ (r - k)) ^ 2 =
      4 ^ (r - k) * ((r : ℝ) ^ (r - 1) * (r : ℝ) ^ (r - k + 1)) := by
    rw [← pow_mul, mul_pow, ← pow_add (r : ℝ) (r - 1),
      show r - 1 + (r - k + 1) = k + (r - k) * 2 by omega, pow_add,
      show (2 : ℝ) ^ ((r - k) * 2) = 4 ^ (r - k) by rw [mul_comm, pow_mul]; norm_num]
    ring
  calc (r : ℝ) ^ k * (r.choose k : ℝ) * ((2 * r : ℝ) ^ (r - k)) ^ 2
      = (r.choose k : ℝ) * ((r : ℝ) ^ k * ((2 * r : ℝ) ^ (r - k)) ^ 2) := by ring
    _ = (r.choose k : ℝ) * (4 ^ (r - k) * ((r : ℝ) ^ (r - 1) * (r : ℝ) ^ (r - k + 1))) := by
        rw [hexp]
    _ ≤ 2 ^ r * (4 ^ (r - k) * ((r : ℝ) ^ (r - 1) * (2 ^ k * (3 ^ k * k.factorial)))) := by
        gcongr
    _ = (2 ^ r * 4 ^ (r - k) * 6 ^ k) * (r : ℝ) ^ (r - 1) * k.factorial := by
        rw [show (6 : ℝ) ^ k = 2 ^ k * 3 ^ k by rw [← mul_pow]; norm_num]; ring
    _ ≤ 16 ^ r * (r : ℝ) ^ (r - 1) * k.factorial := by
        gcongr
        -- `2^r 4^{r-k} 6^k ≤ 16^r`
        have h1 : (4 : ℝ) ^ (r - k) * 6 ^ k ≤ 8 ^ r := by
          calc (4 : ℝ) ^ (r - k) * 6 ^ k ≤ 8 ^ (r - k) * 8 ^ k := by gcongr <;> norm_num
            _ = 8 ^ r := by rw [← pow_add, Nat.sub_add_cancel hkr]
        calc (2 : ℝ) ^ r * 4 ^ (r - k) * 6 ^ k = 2 ^ r * (4 ^ (r - k) * 6 ^ k) := by ring
          _ ≤ 2 ^ r * 8 ^ r := by gcongr
          _ = 16 ^ r := by rw [← mul_pow]; norm_num

end VSPSqrt.Thm64Aux

open VSPSqrt VSPSqrt.Thm64Aux in
theorem solution {r : ℕ} (hr : 1 ≤ r) {N : Fin r → ℕ} (A : Tensor ℝ r N) (q : ℝ)
    (hq : 2 ≤ q) :
    eLpNorm (evalT A) (ENNReal.ofReal q) (slotLaw N) ≤
      ENNReal.ofReal (4 ^ r * (q ^ (((r / 2 : ℕ) : ℝ) / 2) * hsNorm A +
        (r : ℝ) ^ (((r : ℝ) - 1) / 2) * maxPartTerm A q)) := by
  classical
  set H : Finset (Fin r) → ℝ → ℝ := fun T => momentGrowth A T with hH
  set h := r / 2 with hh
  set k := h + 1 with hk
  have hkr : k ≤ r := by omega
  have hk1 : 1 ≤ k := by omega
  set a2 := hsNorm A ^ 2 with ha2
  set Nst := maxPartTerm A q with hNst
  have hNst0 : 0 ≤ Nst := maxPartTerm_nonneg A q (by linarith)
  set S := ∑ U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)), H U q with hS
  set R : ℝ := (r : ℝ) with hR
  have hR0 : 0 ≤ R := by positivity
  have ha20 : 0 ≤ a2 := by positivity
  have hH0 : ∀ T s, 0 ≤ H T s := fun T s => by simp only [hH, momentGrowth]; positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun U _ => hH0 U q
  have hq0 : 0 < q := by linarith
  -- Lemma 6.3 for the top sets: finiteness and the bound
  have hfin : ∀ U : Finset (Fin r), 1 ≤ U.card →
      eLpNorm (partialSup A U) (ENNReal.ofReal q) (slotLaw N) ≠ ⊤ ∧
      (eLpNorm (partialSup A U) (ENNReal.ofReal q) (slotLaw N)).toReal * q ^ ((U.card : ℝ) / 2) ≤
        (2 * (r : ℝ)) ^ (r - U.card) * Nst := by
    intro U hU
    have h63 := lemma_6_3 A U hU q hq
    have hpos : 0 < q ^ ((U.card : ℝ) / 2) := Real.rpow_pos_of_pos hq0 _
    have hne : eLpNorm (partialSup A U) (ENNReal.ofReal q) (slotLaw N) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (by simpa using hpos)] at h63
      exact ENNReal.ofReal_ne_top (top_le_iff.mp h63)
    refine ⟨hne, ?_⟩
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul hpos.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h63
    linarith
  have hF1 : ∀ T, H T 2 ≤ a2 := fun T => (lemma_6_1 A T).1
  have hF2 : ∀ T, ∀ s : ℝ, 2 ≤ s → ∃ D : ℝ, HasDerivAt (H T) D s ∧
      D ≤ ∑ b ∈ Finset.univ \ T, H (insert b T) s := fun T => (lemma_6_1 A T).2
  have hF3 : ∀ U : Finset (Fin r), U.card = k → ∀ s ∈ Set.Icc (2 : ℝ) q, H U s ≤ H U q := by
    intro U hU s hs
    have hne := (hfin U (hU ▸ hk1)).1
    have hmono := eLpNorm_mono_exponent_any (μ := slotLaw N) (partialSup A U)
      (by linarith [hs.1] : (0 : ℝ) < s) hs.2
    simp only [hH, momentGrowth]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hne hmono) 2
  -- the comparison argument, by induction on the number of remaining steps
  have claim : ∀ m : ℕ, ∀ T : Finset (Fin r), T.card + m = k →
      ∀ s ∈ Set.Icc (2 : ℝ) q, H T s ≤ Bd R a2 S m s := by
    intro m
    induction m with
    | zero =>
      intro T hT s hs
      rw [Bd_zero]
      refine (hF3 T (by simpa using hT) s hs).trans ?_
      exact Finset.single_le_sum (f := fun U => H U q) (fun U _ => hH0 U q)
        (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by simpa using hT⟩)
    | succ m ih =>
      intro T hT s hs
      choose! D hDd hDle using hF2 T
      set f := fun t => Bd R a2 S (m + 1) t - H T t with hf
      have hmono : MonotoneOn f (Set.Icc 2 q) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 2 q)
          (f' := fun t => R * Bd R a2 S m t - D t) ?_ ?_ ?_
        · intro t ht
          exact ((hasDerivAt_Bd R a2 S m t).sub (hDd t ht.1)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact ((hasDerivAt_Bd R a2 S m t).sub (hDd t ht.1.le)).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht2 : 2 ≤ t := ht.1.le
          have hle := hDle t ht2
          have hsum : ∑ b ∈ Finset.univ \ T, H (insert b T) t ≤
              ∑ _b ∈ Finset.univ \ T, Bd R a2 S m t := by
            refine Finset.sum_le_sum fun b hb => ih _ ?_ t ⟨ht2, ht.2.le⟩
            have hbT : b ∉ T := (Finset.mem_sdiff.1 hb).2
            rw [Finset.card_insert_of_notMem hbT]; omega
          rw [Finset.sum_const, nsmul_eq_mul] at hsum
          have hcard : ((Finset.univ \ T).card : ℝ) ≤ R := by
            rw [hR]; exact_mod_cast (Finset.card_le_univ _).trans (Fintype.card_fin r).le
          have hB0 := Bd_nonneg hR0 ha20 hS0 m ht2
          have : ((Finset.univ \ T).card : ℝ) * Bd R a2 S m t ≤ R * Bd R a2 S m t :=
            mul_le_mul_of_nonneg_right hcard hB0
          show 0 ≤ R * Bd R a2 S m t - D t
          linarith
      have h2 : f 2 ≤ f s := hmono ⟨le_refl 2, hq⟩ hs hs.1
      simp only [hf, Bd_succ_two] at h2
      have := hF1 T
      linarith
  have hmain := claim k ∅ (by simp) q ⟨hq, le_refl q⟩
  -- bound on `S`
  set Bq : ℝ := (2 * (r : ℝ)) ^ (r - k) * Nst with hBq
  have hSb : S ≤ (r.choose k : ℝ) * (Bq ^ 2 / q ^ k) := by
    have hU : ∀ U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)),
        H U q ≤ Bq ^ 2 / q ^ k := by
      intro U hU
      have hUc := (Finset.mem_powersetCard.1 hU).2
      obtain ⟨_, hb⟩ := hfin U (hUc ▸ hk1)
      rw [hUc] at hb
      have hqk : (q ^ ((k : ℝ) / 2)) ^ 2 = q ^ k := by
        rw [← Real.rpow_natCast (q ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul hq0.le,
          show (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      simp only [hH, momentGrowth]
      rw [le_div_iff₀ (by positivity)]
      calc (eLpNorm (partialSup A U) (ENNReal.ofReal q) (slotLaw N)).toReal ^ 2 * q ^ k
          = ((eLpNorm (partialSup A U) (ENNReal.ofReal q) (slotLaw N)).toReal *
              q ^ ((k : ℝ) / 2)) ^ 2 := by rw [mul_pow, hqk]
        _ ≤ Bq ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
    calc S ≤ ∑ _U ∈ Finset.powersetCard k (Finset.univ : Finset (Fin r)), Bq ^ 2 / q ^ k :=
          Finset.sum_le_sum hU
      _ = (r.choose k : ℝ) * (Bq ^ 2 / q ^ k) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  -- the two terms
  have hT1 : ∑ l ∈ Finset.range k, R ^ l * e l q ≤ 16 ^ r * q ^ h := by
    have hq1 : (1 : ℝ) ≤ q := by linarith
    calc ∑ l ∈ Finset.range k, R ^ l * e l q
        ≤ ∑ l ∈ Finset.range k, q ^ h * (R ^ l / l.factorial) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hlh : l ≤ h := by have := Finset.mem_range.1 hl; omega
          unfold e
          have h1 : (q - 2) ^ l ≤ q ^ h :=
            (pow_le_pow_left₀ (by linarith) (by linarith) l).trans (pow_le_pow_right₀ hq1 hlh)
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
          nlinarith [pow_nonneg hR0 l]
      _ = q ^ h * ∑ l ∈ Finset.range k, R ^ l / l.factorial := by rw [Finset.mul_sum]
      _ ≤ q ^ h * Real.exp R := by gcongr; exact Real.sum_le_exp_of_nonneg hR0 k
      _ ≤ q ^ h * 16 ^ r := by
          gcongr
          rw [hR, ← Real.exp_one_pow]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le
            (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith) r
      _ = 16 ^ r * q ^ h := by ring
  have hT2 : R ^ k * e k q * S ≤ 16 ^ r * (r : ℝ) ^ (r - 1) * Nst ^ 2 := by
    have hek : e k q ≤ q ^ k / k.factorial := by
      unfold e; gcongr <;> linarith
    have hnum := numeric r hr
    rw [← hk] at hnum
    have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    calc R ^ k * e k q * S ≤ R ^ k * (q ^ k / k.factorial) * ((r.choose k : ℝ) * (Bq ^ 2 / q ^ k)) := by
          have := e_nonneg k hq; gcongr
      _ = ((r : ℝ) ^ k * (r.choose k : ℝ) * ((2 * r : ℝ) ^ (r - k)) ^ 2) * Nst ^ 2 /
            k.factorial := by
          rw [hBq, hR]; field_simp
      _ ≤ (16 ^ r * (r : ℝ) ^ (r - 1) * k.factorial) * Nst ^ 2 / k.factorial := by gcongr
      _ = 16 ^ r * (r : ℝ) ^ (r - 1) * Nst ^ 2 := by field_simp
  -- combine
  set X : ℝ := 4 ^ r * (q ^ ((h : ℝ) / 2) * hsNorm A) with hX
  set Y : ℝ := 4 ^ r * ((r : ℝ) ^ (((r : ℝ) - 1) / 2) * Nst) with hY
  have hX0 : 0 ≤ X := mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hY0 : 0 ≤ Y := mul_nonneg (by positivity) (mul_nonneg (by positivity) hNst0)
  have hX2 : X ^ 2 = 16 ^ r * q ^ h * a2 := by
    rw [hX, mul_pow, mul_pow, ← Real.rpow_natCast (q ^ ((h : ℝ) / 2)) 2, ← Real.rpow_mul hq0.le,
      show (h : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((h : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      ← pow_mul, ha2, show (4 : ℝ) ^ (r * 2) = 16 ^ r by rw [pow_mul']; norm_num]
    ring
  have hY2 : Y ^ 2 = 16 ^ r * (r : ℝ) ^ (r - 1) * Nst ^ 2 := by
    rw [hY, mul_pow, mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (((r : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul (by positivity),
      show ((r : ℝ) - 1) / 2 * ((2 : ℕ) : ℝ) = (((r - 1 : ℕ) : ℕ) : ℝ) by
        rw [Nat.cast_sub hr]; push_cast; ring,
      Real.rpow_natCast, ← pow_mul, show (4 : ℝ) ^ (r * 2) = 16 ^ r by rw [pow_mul']; norm_num]
    ring
  have hH0q : H ∅ q ≤ (X + Y) ^ 2 := by
    refine hmain.trans ?_
    unfold Bd
    have h1 : a2 * ∑ l ∈ Finset.range k, R ^ l * e l q ≤ X ^ 2 := by
      rw [hX2]; nlinarith [hT1]
    nlinarith [hT2, hY2]
  -- identify `H ∅ q` with the moment of `evalT A`
  have hev : eLpNorm (evalT A) (ENNReal.ofReal q) (slotLaw N) =
      eLpNorm (partialSup A ∅) (ENNReal.ofReal q) (slotLaw N) := by
    have : partialSup A ∅ = fun G => ‖evalT A G‖ := by
      funext G; rw [partialSup_empty, Real.norm_eq_abs]
    rw [this, eLpNorm_norm]
  have hne : eLpNorm (evalT A) (ENNReal.ofReal q) (slotLaw N) ≠ ⊤ :=
    (memLp_evalT A q hq0.le).eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hne]
  apply ENNReal.ofReal_le_ofReal
  have hsq : (eLpNorm (evalT A) (ENNReal.ofReal q) (slotLaw N)).toReal ^ 2 ≤ (X + Y) ^ 2 := by
    rw [hev]; exact hH0q
  have hle := (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) two_ne_zero).mp hsq
  refine hle.trans (le_of_eq ?_)
  rw [hX, hY, hh]; ring
