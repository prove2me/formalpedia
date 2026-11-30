-- Prove2me | Definitions.hex_e9.hex_c9.Def_CommThresholdPR_StrongConverse_LibCore
-- name    : CommThresholdPR_StrongConverse_LibCore
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:20:38.862464+00:00
-- url     : https://prove2.me/theorems/e9c90de6-bf30-52e1-9a9e-098d62f5ab78
-- title:
--   Finite probability and information library (Exact Communication Threshold)
-- statement:
--   A support library of elementary facts about finite probability laws and Shannon information (in bits), stated for the platform's quantities `prob`, `cprob`, `condition`, `entropy`, `condEntropy` and `cmi` of the *Exact Communication Threshold* development.
--
--   For a finite probability law $p$ on $\Omega$ and finite-valued variables $f,g,h$ it provides: basic rules for probabilities of events (complements, unions, total probability, pushforwards, mixtures, conditioning on events of positive probability); nonnegativity and the bound $H(f)\le\log_2|Z|$ for entropy; invariance of entropy under almost surely bijective relabelling and monotonicity under almost sure functions; subadditivity and strong subadditivity
--   $$
--   H(f,g,h)+H(h)\le H(f,h)+H(g,h);
--   $$
--   and for conditional mutual information $I(X;Y\mid Z)$: nonnegativity, symmetry, the chain rules, vanishing when one argument is determined by the condition or under conditional independence, and the averaging identity $I(X;Y\mid Z,W)=\sum_w \Pr[W=w]\,I(X;Y\mid Z)_{p(\cdot\mid W=w)}$.
--
--   These are the standard identities of Cover–Thomas, Ch. 2, used throughout Suruga's proof (Facts 2.1–2.2).
-- source:
--   Suruga, STOC 2027 submission #304, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/304.pdf, §2.3–2.4 (Facts 2.1–2.2); Cover–Thomas Ch. 2

import Definitions.hex_42.hex_9a.Def_CommThresholdPR_StrongConverse_Simulation

/-!
# CT.Core — finite probability, entropy and conditional mutual information

Interface module (owner: fork CORE). Other modules may use every statement here.
All quantities are the platform ones (`prob`, `cprob`, `condition`, `entropy`,
`condEntropy`, `cmi` from `Def_CommThresholdPR_StrongConverse_FiniteInfo`).
Fully proved (no sorry).
-/

noncomputable section
open scoped BigOperators

namespace CommThresholdPR.StrongConverse

section Prob
variable {Ω : Type} [Fintype Ω]

theorem pmf_sum_toReal (p : PMF Ω) : ∑ ω, (p ω).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun ω _ => p.apply_ne_top ω), h]
  simp

theorem pmf_toReal_nonneg (p : PMF Ω) (ω : Ω) : 0 ≤ (p ω).toReal := ENNReal.toReal_nonneg

theorem pmf_toReal_le_one (p : PMF Ω) (ω : Ω) : (p ω).toReal ≤ 1 := by
  rw [← pmf_sum_toReal p]
  exact Finset.single_le_sum (fun i _ => pmf_toReal_nonneg p i) (Finset.mem_univ ω)

theorem mem_support_iff_toReal_pos (p : PMF Ω) (ω : Ω) :
    ω ∈ p.support ↔ 0 < (p ω).toReal := by
  rw [PMF.mem_support_iff, ENNReal.toReal_pos_iff]
  constructor
  · intro h; exact ⟨pos_iff_ne_zero.2 h, lt_top_iff_ne_top.2 (p.apply_ne_top ω)⟩
  · intro h; exact h.1.ne'

theorem toReal_eq_zero_iff_not_mem (p : PMF Ω) (ω : Ω) :
    (p ω).toReal = 0 ↔ ω ∉ p.support := by
  rw [mem_support_iff_toReal_pos]
  constructor
  · intro h; rw [h]; exact lt_irrefl 0
  · intro h; exact le_antisymm (not_lt.1 h) (pmf_toReal_nonneg p ω)

theorem map_apply_toReal {Ω' : Type} [Fintype Ω'] [DecidableEq Ω] (p : PMF Ω') (f : Ω' → Ω)
    (ω : Ω) : ((p.map f) ω).toReal = ∑ a, if f a = ω then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : f a = ω
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]; rfl
  · intro a _; split_ifs
    · exact p.apply_ne_top a
    · exact ENNReal.zero_ne_top

theorem bind_apply_toReal {Ω' : Type} [Fintype Ω'] (p : PMF Ω') (k : Ω' → PMF Ω) (ω : Ω) :
    ((p.bind k) ω).toReal = ∑ a, (p a).toReal * (k a ω).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro a _; exact ENNReal.mul_ne_top (p.apply_ne_top a) ((k a).apply_ne_top ω)

theorem prob_def (p : PMF Ω) (E : Ω → Prop) [DecidablePred E] :
    prob p E = ∑ ω, if E ω then (p ω).toReal else 0 := by
  unfold prob; exact Finset.sum_congr rfl fun z _ => by congr

theorem prob_nonneg (p : PMF Ω) (E : Ω → Prop) : 0 ≤ prob p E := by
  classical
  rw [prob_def]
  exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp)

theorem prob_le_one (p : PMF Ω) (E : Ω → Prop) : prob p E ≤ 1 := by
  classical
  rw [prob_def, ← pmf_sum_toReal p]
  exact Finset.sum_le_sum (fun ω _ => by split_ifs <;> simp)

theorem prob_true (p : PMF Ω) : prob p (fun _ => True) = 1 := by
  classical
  rw [prob_def]; simp only [if_true]; exact pmf_sum_toReal p

theorem prob_false (p : PMF Ω) : prob p (fun _ => False) = 0 := by
  classical
  rw [prob_def]; simp

theorem prob_mono (p : PMF Ω) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob p E ≤ prob p F := by
  classical
  rw [prob_def, prob_def]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  by_cases hE : E ω
  · rw [if_pos hE, if_pos (h ω hE)]
  · rw [if_neg hE]; split_ifs <;> simp

theorem prob_congr (p : PMF Ω) {E F : Ω → Prop} (h : ∀ ω ∈ p.support, (E ω ↔ F ω)) :
    prob p E = prob p F := by
  classical
  rw [prob_def, prob_def]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hs : ω ∈ p.support
  · by_cases hE : E ω
    · rw [if_pos hE, if_pos ((h ω hs).1 hE)]
    · rw [if_neg hE, if_neg (fun hF => hE ((h ω hs).2 hF))]
  · have : (p ω).toReal = 0 := (toReal_eq_zero_iff_not_mem p ω).2 hs
    rw [this]; simp

theorem prob_not (p : PMF Ω) (E : Ω → Prop) :
    prob p (fun ω => ¬ E ω) = 1 - prob p E := by
  classical
  rw [prob_def, prob_def, ← pmf_sum_toReal p, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hE : E ω <;> simp [hE]

theorem prob_add_disjoint (p : PMF Ω) (E F : Ω → Prop) (h : ∀ ω, E ω → ¬ F ω) :
    prob p (fun ω => E ω ∨ F ω) = prob p E + prob p F := by
  classical
  rw [prob_def, prob_def, prob_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hE : E ω
  · have := h ω hE; simp [hE, this]
  · by_cases hF : F ω <;> simp [hE, hF]

theorem prob_or_le (p : PMF Ω) (E F : Ω → Prop) :
    prob p (fun ω => E ω ∨ F ω) ≤ prob p E + prob p F := by
  classical
  rw [prob_def, prob_def, prob_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  have := pmf_toReal_nonneg p ω
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF, this]

theorem prob_eq_sum {W : Type} [Fintype W] (p : PMF Ω) (E : Ω → Prop) (w : Ω → W) :
    prob p E = ∑ c, prob p (fun ω => E ω ∧ w ω = c) := by
  classical
  simp only [prob_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hE : E ω
  · simp [hE]
  · simp [hE]

theorem prob_map {Ω' : Type} [Fintype Ω'] (p : PMF Ω') (f : Ω' → Ω) (E : Ω → Prop) :
    prob (p.map f) E = prob p (fun a => E (f a)) := by
  classical
  simp only [prob_def, map_apply_toReal]
  calc ∑ ω, (if E ω then ∑ a, (if f a = ω then (p a).toReal else 0) else 0)
      = ∑ ω, ∑ a, (if f a = ω then (if E ω then (p a).toReal else 0) else 0) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : E ω <;> simp [h]
    _ = ∑ a, ∑ ω, (if f a = ω then (if E ω then (p a).toReal else 0) else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_ite_eq]; simp

theorem prob_bind {Ω' : Type} [Fintype Ω'] (p : PMF Ω') (k : Ω' → PMF Ω) (E : Ω → Prop) :
    prob (p.bind k) E = ∑ a, (p a).toReal * prob (k a) E := by
  classical
  simp only [prob_def, bind_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases hE : E ω <;> simp [hE]

theorem prob_pure (a : Ω) (E : Ω → Prop) [Decidable (E a)] :
    prob (PMF.pure a) E = if E a then 1 else 0 := by
  classical
  rw [prob_def]
  rw [Finset.sum_eq_single a]
  · by_cases h : E a <;> simp [h, PMF.pure_apply]
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp

theorem prob_pos_iff (p : PMF Ω) (E : Ω → Prop) :
    0 < prob p E ↔ ∃ ω ∈ p.support, E ω := by
  classical
  rw [prob_def, Finset.sum_pos_iff_of_nonneg (fun ω _ => by split_ifs <;> simp)]
  constructor
  · rintro ⟨ω, _, h⟩
    by_cases hE : E ω
    · rw [if_pos hE] at h; exact ⟨ω, (mem_support_iff_toReal_pos p ω).2 h, hE⟩
    · rw [if_neg hE] at h; exact absurd h (lt_irrefl 0)
  · rintro ⟨ω, hs, hE⟩
    exact ⟨ω, Finset.mem_univ _, by rw [if_pos hE]; exact (mem_support_iff_toReal_pos p ω).1 hs⟩

theorem prob_eq_one_of_forall (p : PMF Ω) (E : Ω → Prop) (h : ∀ ω ∈ p.support, E ω) :
    prob p E = 1 := by
  rw [prob_congr p (F := fun _ => True) (fun ω hω => ⟨fun _ => trivial, fun _ => h ω hω⟩)]
  exact prob_true p

theorem prob_eq_zero_of_forall (p : PMF Ω) (E : Ω → Prop) (h : ∀ ω ∈ p.support, ¬ E ω) :
    prob p E = 0 := by
  rw [prob_congr p (F := fun _ => False) (fun ω hω => ⟨fun hE => h ω hω hE, fun h => h.elim⟩)]
  exact prob_false p

theorem condition_apply_toReal (p : PMF Ω) (F : Ω → Prop) [DecidablePred F]
    (h : 0 < prob p F) (ω : Ω) :
    (condition p F ω).toReal = if F ω then (p ω).toReal / prob p F else 0 := by
  classical
  have hex : ∃ z, F z ∧ z ∈ p.support := by
    obtain ⟨z, hz, hF⟩ := (prob_pos_iff p F).1 h; exact ⟨z, hF, hz⟩
  have hsum : (∑' a', ({z | F z} : Set Ω).indicator p a').toReal = prob p F := by
    rw [tsum_fintype, ENNReal.toReal_sum (fun a _ => by
      unfold Set.indicator; split_ifs; exacts [p.apply_ne_top a, ENNReal.zero_ne_top]), prob_def]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hF : F a <;> simp [Set.indicator, hF]
  unfold condition
  rw [dif_pos hex, PMF.filter_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, hsum]
  by_cases hF : F ω
  · simp [Set.indicator, hF, div_eq_mul_inv]
  · simp [Set.indicator, hF]

theorem condition_of_prob_eq_zero (p : PMF Ω) (F : Ω → Prop) (h : prob p F = 0) :
    condition p F = p := by
  classical
  unfold condition
  rw [dif_neg]
  rintro ⟨z, hF, hz⟩
  have := (prob_pos_iff p F).2 ⟨z, hz, hF⟩
  rw [h] at this; exact lt_irrefl 0 this

theorem mem_support_condition (p : PMF Ω) (F : Ω → Prop) (h : 0 < prob p F) (ω : Ω) :
    ω ∈ (condition p F).support ↔ ω ∈ p.support ∧ F ω := by
  classical
  rw [mem_support_iff_toReal_pos, condition_apply_toReal p F h, mem_support_iff_toReal_pos]
  by_cases hF : F ω
  · rw [if_pos hF]; simp only [hF, and_true]
    exact ⟨fun h' => by
      by_contra hc; push Not at hc
      have : (p ω).toReal / prob p F ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc h.le
      linarith, fun h' => div_pos h' h⟩
  · rw [if_neg hF]; simp [hF]

theorem prob_condition (p : PMF Ω) (E F : Ω → Prop) (h : 0 < prob p F) :
    prob (condition p F) E = cprob p E F := by
  classical
  unfold cprob
  rw [prob_def, prob_def (p := p) (E := fun ω => E ω ∧ F ω), Finset.sum_div]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [condition_apply_toReal p F h]
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF]

theorem prob_condition_mul (p : PMF Ω) (E F : Ω → Prop) :
    prob (condition p F) E * prob p F = prob p (fun ω => E ω ∧ F ω) := by
  rcases (prob_nonneg p F).eq_or_lt with h | h
  · rw [← h, mul_zero]
    refine (le_antisymm ?_ (prob_nonneg _ _)).symm
    rw [h]; exact prob_mono p (fun ω h' => h'.2)
  · rw [prob_condition p E F h]; unfold cprob; field_simp

theorem cprob_nonneg (p : PMF Ω) (E F : Ω → Prop) : 0 ≤ cprob p E F :=
  div_nonneg (prob_nonneg _ _) (prob_nonneg _ _)

theorem cprob_le_one (p : PMF Ω) (E F : Ω → Prop) : cprob p E F ≤ 1 := by
  unfold cprob
  rcases (prob_nonneg p F).eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_one h]; exact prob_mono p (fun ω h' => h'.2)

theorem cprob_mul (p : PMF Ω) (E F : Ω → Prop) (h : 0 < prob p F) :
    cprob p E F * prob p F = prob p (fun ω => E ω ∧ F ω) := by
  unfold cprob; field_simp

end Prob

/-! ## Entropy helpers -/
section EntropyAux

theorem map_apply_toReal' {Ω' Z : Type} [Fintype Ω'] [DecidableEq Z] (p : PMF Ω') (f : Ω' → Z)
    (z : Z) : ((p.map f) z).toReal = ∑ a, if f a = z then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : f a = z
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]; rfl
  · intro a _; split_ifs
    · exact p.apply_ne_top a
    · exact ENNReal.zero_ne_top

theorem sum_map_toReal {Ω' Z : Type} [Fintype Ω'] [Fintype Z] (p : PMF Ω') (φ : Ω' → Z)
    (G : Z → ℝ) : ∑ z, ((p.map φ) z).toReal * G z = ∑ a, (p a).toReal * G (φ a) := by
  classical
  simp_rw [map_apply_toReal, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul, Finset.sum_ite_eq]

theorem map_toReal_eq_prob {Ω' Z : Type} [Fintype Ω'] (p : PMF Ω') (φ : Ω' → Z) (z : Z) :
    ((p.map φ) z).toReal = prob p (fun a => φ a = z) := by
  classical
  rw [map_apply_toReal', prob_def]

theorem entropy_def' {Ω Z : Type} [Fintype Z] (p : PMF Ω) (f : Ω → Z) :
    entropy p f = -∑ z, ((p.map f) z).toReal * Real.logb 2 (((p.map f) z).toReal) := rfl

/-- Entropy as an expectation over the base law. -/
theorem entropy_eq_sum_base {Ω Z : Type} [Fintype Ω] [Fintype Z] (p : PMF Ω) (f : Ω → Z) :
    entropy p f = -∑ a, (p a).toReal * Real.logb 2 (((p.map f) (f a)).toReal) := by
  rw [entropy_def', sum_map_toReal p f (fun z => Real.logb 2 (((p.map f) z).toReal))]

theorem toReal_le_map_toReal {Ω Z : Type} [Fintype Ω] (p : PMF Ω) (f : Ω → Z) (a : Ω) :
    (p a).toReal ≤ ((p.map f) (f a)).toReal := by
  classical
  rw [map_apply_toReal']
  have := Finset.single_le_sum (f := fun b => if f b = f a then (p b).toReal else 0)
    (fun b _ => by split_ifs <;> simp) (Finset.mem_univ a)
  simpa using this

/-- Gibbs inequality in natural logarithms. -/
theorem gibbs {ι : Type} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, 0 < a i → 0 < b i) (hsum : ∑ i, b i ≤ ∑ i, a i) :
    ∑ i, a i * Real.log (b i) ≤ ∑ i, a i * Real.log (a i) := by
  have key : ∀ i, a i * Real.log (b i) - a i * Real.log (a i) ≤ b i - a i := by
    intro i
    rcases (ha i).eq_or_lt with h0 | h0
    · rw [← h0]; simp [hb i]
    · have hbi := hab i h0
      have := Real.log_le_sub_one_of_pos (div_pos hbi h0)
      rw [Real.log_div hbi.ne' h0.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left this h0.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ h0.ne'] at h2
      linarith
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at this
  linarith

theorem gibbs_logb {ι : Type} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, 0 < a i → 0 < b i) (hsum : ∑ i, b i ≤ ∑ i, a i) :
    ∑ i, a i * Real.logb 2 (b i) ≤ ∑ i, a i * Real.logb 2 (a i) := by
  have h := gibbs a b ha hb hab hsum
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right h hl.le

theorem map_congr_ae {Ω Z W : Type} (p : PMF Ω) (f : Ω → Z) (g : Ω → W) (φ : Z → W)
    (h : ∀ ω ∈ p.support, g ω = φ (f ω)) : p.map g = (p.map f).map φ := by
  rw [PMF.map_comp]
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]; rfl
  · have : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [this]

end EntropyAux

/-! ## Entropy -/
section Entropy
variable {Ω : Type}

theorem entropy_nonneg {Z : Type} [Fintype Z] (p : PMF Ω) (f : Ω → Z) :
    0 ≤ entropy p f := by
  rw [entropy_def', neg_nonneg]
  refine Finset.sum_nonpos fun z _ => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (pmf_toReal_nonneg _ _)
    (Real.logb_nonpos (by norm_num) (pmf_toReal_nonneg _ _) (pmf_toReal_le_one _ _))

theorem entropy_map {Ω' Z : Type} [Fintype Z] (p : PMF Ω') (g : Ω' → Ω) (f : Ω → Z) :
    entropy (p.map g) f = entropy p (fun a => f (g a)) := by
  rw [entropy_def', entropy_def', PMF.map_comp]; rfl

theorem entropy_id {Z : Type} [Fintype Z] (q : PMF Z) :
    entropy q id = -∑ z, (q z).toReal * Real.logb 2 (q z).toReal := by
  rw [entropy_def', PMF.map_id]

/-- Data processing on a finite law. -/
theorem entropy_comp_le_id {Z W : Type} [Fintype Z] [Fintype W] (q : PMF Z) (φ : Z → W) :
    entropy q φ ≤ entropy q id := by
  rw [entropy_eq_sum_base, entropy_id, neg_le_neg_iff]
  refine Finset.sum_le_sum fun z _ => ?_
  rcases (pmf_toReal_nonneg q z).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) h0 (toReal_le_map_toReal q φ z)) h0.le

theorem entropy_le_of_ae {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (g : Ω → W) (φ : Z → W) (h : ∀ ω ∈ p.support, g ω = φ (f ω)) :
    entropy p g ≤ entropy p f := by
  have e1 : entropy p g = entropy (p.map f) φ := by
    rw [entropy_def', entropy_def', map_congr_ae p f g φ h]
  have e2 : entropy p f = entropy (p.map f) id := by
    rw [entropy_map]; rfl
  rw [e1, e2]; exact entropy_comp_le_id _ φ

theorem entropy_congr_ae {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (g : Ω → W) (φ : Z → W) (ψ : W → Z) (h1 : ∀ ω ∈ p.support, g ω = φ (f ω))
    (h2 : ∀ ω ∈ p.support, f ω = ψ (g ω)) :
    entropy p g = entropy p f :=
  le_antisymm (entropy_le_of_ae p f g φ h1) (entropy_le_of_ae p g f ψ h2)

theorem entropy_comp_inj {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (φ : Z → W) (hφ : Function.Injective φ) :
    entropy p (fun ω => φ (f ω)) = entropy p f := by
  obtain ⟨ω0, _⟩ := p.support_nonempty
  have : Nonempty Z := ⟨f ω0⟩
  exact entropy_congr_ae p f _ φ (Function.invFun φ) (fun _ _ => rfl)
    (fun ω _ => (Function.leftInverse_invFun hφ (f ω)).symm)

theorem entropy_congr {Z : Type} [Fintype Z] (p : PMF Ω) {f g : Ω → Z}
    (h : ∀ ω ∈ p.support, f ω = g ω) : entropy p f = entropy p g :=
  (entropy_congr_ae p g f id id (fun ω hω => h ω hω) (fun ω hω => (h ω hω).symm))

theorem entropy_const {Z : Type} [Fintype Z] (p : PMF Ω) (c : Z) :
    entropy p (fun _ => c) = 0 := by
  classical
  rw [entropy_def']
  have : p.map (fun _ => c) = PMF.pure c := PMF.map_const p c
  rw [this, neg_eq_zero]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z = c <;> simp [PMF.pure_apply, hz]

theorem entropy_pair_comm {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (g : Ω → W) : entropy p (fun ω => (f ω, g ω)) = entropy p (fun ω => (g ω, f ω)) :=
  entropy_congr_ae p _ _ Prod.swap Prod.swap (fun _ _ => rfl) (fun _ _ => rfl)

theorem entropy_le_pair {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (g : Ω → W) : entropy p f ≤ entropy p (fun ω => (f ω, g ω)) :=
  entropy_le_of_ae p _ f Prod.fst (fun _ _ => rfl)

/-- Subadditivity on a finite product law. -/
theorem entropy_pair_le_add_aux {Z W : Type} [Fintype Z] [Fintype W] (q : PMF (Z × W)) :
    entropy q id ≤ entropy q Prod.fst + entropy q Prod.snd := by
  rw [entropy_eq_sum_base q Prod.fst, entropy_eq_sum_base q Prod.snd, entropy_id]
  have hb : ∀ t : Z × W, 0 ≤ ((q.map Prod.fst) t.1).toReal * ((q.map Prod.snd) t.2).toReal :=
    fun t => mul_nonneg (pmf_toReal_nonneg _ _) (pmf_toReal_nonneg _ _)
  have g := gibbs_logb (fun t => (q t).toReal)
    (fun t => ((q.map Prod.fst) t.1).toReal * ((q.map Prod.snd) t.2).toReal)
    (fun t => pmf_toReal_nonneg _ _) hb
    (fun t ht => mul_pos (lt_of_lt_of_le ht (toReal_le_map_toReal q Prod.fst t))
      (lt_of_lt_of_le ht (toReal_le_map_toReal q Prod.snd t)))
    (by
      rw [Fintype.sum_prod_type, pmf_sum_toReal]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, pmf_sum_toReal]; norm_num)
  have : ∀ t : Z × W, (q t).toReal * Real.logb 2 (((q.map Prod.fst) t.1).toReal *
      ((q.map Prod.snd) t.2).toReal) = (q t).toReal * Real.logb 2 ((q.map Prod.fst) t.1).toReal
      + (q t).toReal * Real.logb 2 ((q.map Prod.snd) t.2).toReal := by
    intro t
    rcases (pmf_toReal_nonneg q t).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [Real.logb_mul (lt_of_lt_of_le h0 (toReal_le_map_toReal q Prod.fst t)).ne'
        (lt_of_lt_of_le h0 (toReal_le_map_toReal q Prod.snd t)).ne', mul_add]
  simp_rw [this, Finset.sum_add_distrib] at g
  linarith

theorem entropy_pair_le_add {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (g : Ω → W) : entropy p (fun ω => (f ω, g ω)) ≤ entropy p f + entropy p g := by
  have h := entropy_pair_le_add_aux (p.map fun ω => (f ω, g ω))
  rw [entropy_map, entropy_map, entropy_map] at h
  exact h

theorem entropy_le_logb_card_of_mem {Z : Type} [Fintype Z] (p : PMF Ω) (f : Ω → Z)
    (s : Finset Z) (hs : s.Nonempty) (h : ∀ ω ∈ p.support, f ω ∈ s) :
    entropy p f ≤ Real.logb 2 s.card := by
  classical
  have hsupp : ∀ z, 0 < ((p.map f) z).toReal → z ∈ s := by
    intro z hz
    have : z ∈ (p.map f).support := (mem_support_iff_toReal_pos _ _).2 hz
    rw [PMF.support_map] at this
    obtain ⟨ω, hω, rfl⟩ := this
    exact h ω hω
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have g := gibbs_logb (fun z => ((p.map f) z).toReal) (fun z => if z ∈ s then 1 / (s.card : ℝ) else 0)
    (fun z => pmf_toReal_nonneg _ _) (fun z => by split_ifs <;> positivity)
    (fun z hz => by rw [if_pos (hsupp z hz)]; positivity)
    (by rw [pmf_sum_toReal, ← Finset.sum_filter]; simp [hc.ne'])
  have : ∀ z, ((p.map f) z).toReal * Real.logb 2 (if z ∈ s then 1 / (s.card : ℝ) else 0) =
      -(((p.map f) z).toReal * Real.logb 2 s.card) := by
    intro z
    by_cases hz : z ∈ s
    · rw [if_pos hz, one_div, Real.logb_inv]; ring
    · have : ((p.map f) z).toReal = 0 :=
        le_antisymm (not_lt.1 (fun h' => hz (hsupp z h'))) (pmf_toReal_nonneg _ _)
      rw [this]; simp
  simp_rw [this, Finset.sum_neg_distrib, ← Finset.sum_mul, pmf_sum_toReal, one_mul] at g
  rw [entropy_def']; linarith

theorem entropy_le_logb_card {Z : Type} [Fintype Z] (p : PMF Ω) (f : Ω → Z) :
    entropy p f ≤ Real.logb 2 (Fintype.card Z) := by
  obtain ⟨ω0, _⟩ := p.support_nonempty
  have := entropy_le_logb_card_of_mem p f Finset.univ ⟨f ω0, Finset.mem_univ _⟩
    (fun _ _ => Finset.mem_univ _)
  simpa using this

end Entropy

section CondSum
variable {Ω : Type} [Fintype Ω]

theorem entropy_eq_neg_sum_prob {Z : Type} [Fintype Z] (p : PMF Ω) (f : Ω → Z) :
    entropy p f = -∑ z, prob p (fun ω => f ω = z) * Real.logb 2 (prob p (fun ω => f ω = z)) := by
  rw [entropy_def']; simp_rw [map_toReal_eq_prob]

theorem slice_identity {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (w : Ω → W) (c : W) :
    prob p (fun ω => w ω = c) * entropy (condition p (fun ω => w ω = c)) f =
      -∑ z, prob p (fun ω => f ω = z ∧ w ω = c) * Real.logb 2 (prob p (fun ω => f ω = z ∧ w ω = c))
      + prob p (fun ω => w ω = c) * Real.logb 2 (prob p (fun ω => w ω = c)) := by
  set P := prob p (fun ω => w ω = c) with hP
  have hsum : ∑ z, prob p (fun ω => f ω = z ∧ w ω = c) = P := by
    rw [hP, prob_eq_sum p (fun ω => w ω = c) f]
    exact Finset.sum_congr rfl fun z _ => prob_congr p fun ω _ => and_comm
  rcases (prob_nonneg p (fun ω => w ω = c)).eq_or_lt with h0 | h0
  · have hm : ∀ z, prob p (fun ω => f ω = z ∧ w ω = c) = 0 := by
      intro z
      refine le_antisymm ?_ (prob_nonneg _ _)
      rw [h0]; exact prob_mono p fun ω h => h.2
    rw [← hP] at h0
    simp [hm, ← h0]
  · rw [entropy_eq_neg_sum_prob]
    have hc : ∀ z, prob (condition p (fun ω => w ω = c)) (fun ω => f ω = z) =
        prob p (fun ω => f ω = z ∧ w ω = c) / P := by
      intro z; rw [prob_condition p _ _ h0]; rfl
    simp_rw [hc]
    have hterm : ∀ m : ℝ, 0 ≤ m → P * (m / P * Real.logb 2 (m / P)) =
        m * Real.logb 2 m - m * Real.logb 2 P := by
      intro m hm
      rcases hm.eq_or_lt with hm | hm
      · rw [← hm]; simp
      · have hP0 : P ≠ 0 := h0.ne'
        rw [Real.logb_div hm.ne' hP0]; field_simp
    rw [mul_neg, Finset.mul_sum]
    simp_rw [hterm _ (prob_nonneg _ _)]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
    ring

theorem entropy_pair_eq_sum {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (w : Ω → W) :
    entropy p (fun ω => (f ω, w ω)) =
      ∑ c, prob p (fun ω => w ω = c) * entropy (condition p (fun ω => w ω = c)) f +
        entropy p w := by
  simp_rw [slice_identity]
  rw [Finset.sum_add_distrib, entropy_eq_neg_sum_prob p w, entropy_eq_neg_sum_prob,
    Fintype.sum_prod_type, Finset.sum_neg_distrib, Finset.sum_comm]
  have : ∀ (z : Z) (c : W), prob p (fun ω => (f ω, w ω) = (z, c)) =
      prob p (fun ω => f ω = z ∧ w ω = c) := fun z c => prob_congr p fun ω _ => Prod.ext_iff
  simp_rw [this]; ring

end CondSum

section SSA

theorem entropy_ssa_fin {Ω Z W V : Type} [Fintype Ω] [Fintype Z] [Fintype W] [Fintype V]
    (p : PMF Ω) (f : Ω → Z) (g : Ω → W) (h : Ω → V) :
    entropy p (fun ω => (f ω, g ω, h ω)) + entropy p h ≤
      entropy p (fun ω => (f ω, h ω)) + entropy p (fun ω => (g ω, h ω)) := by
  have e0 : entropy p (fun ω => (f ω, g ω, h ω)) = entropy p (fun ω => ((f ω, g ω), h ω)) :=
    entropy_congr_ae p _ _ (fun t => (t.1.1, t.1.2, t.2)) (fun t => ((t.1, t.2.1), t.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [e0, entropy_pair_eq_sum p (fun ω => (f ω, g ω)) h, entropy_pair_eq_sum p f h,
    entropy_pair_eq_sum p g h]
  have : ∀ c, prob p (fun ω => h ω = c) * entropy (condition p (fun ω => h ω = c))
      (fun ω => (f ω, g ω)) ≤ prob p (fun ω => h ω = c) * entropy (condition p (fun ω => h ω = c)) f
      + prob p (fun ω => h ω = c) * entropy (condition p (fun ω => h ω = c)) g := by
    intro c; rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (entropy_pair_le_add _ f g) (prob_nonneg _ _)
  have hs := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => this c)
  rw [Finset.sum_add_distrib] at hs
  linarith

end SSA

section Entropy2
variable {Ω : Type}

theorem entropy_ssa {Z W V : Type} [Fintype Z] [Fintype W] [Fintype V] (p : PMF Ω)
    (f : Ω → Z) (g : Ω → W) (h : Ω → V) :
    entropy p (fun ω => (f ω, g ω, h ω)) + entropy p h ≤
      entropy p (fun ω => (f ω, h ω)) + entropy p (fun ω => (g ω, h ω)) := by
  have := entropy_ssa_fin (p.map fun ω => (f ω, g ω, h ω)) (fun t => t.1) (fun t => t.2.1)
    (fun t => t.2.2)
  simp only [entropy_map] at this
  exact this

theorem entropy_bool (p : PMF Ω) [Fintype Ω] (f : Ω → Bool) :
    entropy p f = WildeQIT.binaryEntropy (prob p (fun ω => f ω = true)) := by
  rw [entropy_eq_neg_sum_prob, Fintype.sum_bool]
  have : prob p (fun ω => f ω = false) = 1 - prob p (fun ω => f ω = true) := by
    rw [← prob_not]; exact prob_congr p fun ω _ => by simp
  rw [this]; unfold WildeQIT.binaryEntropy; ring

end Entropy2

section CMI
variable {Ω : Type}

theorem condEntropy_nonneg {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (w : Ω → W) : 0 ≤ condEntropy p f w := by
  unfold condEntropy
  have := entropy_le_pair p w f
  rw [entropy_pair_comm] at this; linarith

theorem condEntropy_le_entropy {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω) (f : Ω → Z)
    (w : Ω → W) : condEntropy p f w ≤ entropy p f := by
  unfold condEntropy; linarith [entropy_pair_le_add p f w]

theorem condEntropy_le_logb_card {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω)
    (f : Ω → Z) (w : Ω → W) : condEntropy p f w ≤ Real.logb 2 (Fintype.card Z) :=
  (condEntropy_le_entropy p f w).trans (entropy_le_logb_card p f)

theorem condEntropy_anti {Z W V : Type} [Fintype Z] [Fintype W] [Fintype V] (p : PMF Ω)
    (f : Ω → Z) (w : Ω → W) (v : Ω → V) :
    condEntropy p f (fun ω => (w ω, v ω)) ≤ condEntropy p f w := by
  unfold condEntropy
  have h := entropy_ssa p f v w
  have e1 : entropy p (fun ω => (f ω, w ω, v ω)) = entropy p (fun ω => (f ω, v ω, w ω)) :=
    entropy_congr_ae p _ _ (fun t => (t.1, t.2.2, t.2.1)) (fun t => (t.1, t.2.2, t.2.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have e2 := entropy_pair_comm p w v
  linarith

theorem condEntropy_eq_zero_of_ae {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω)
    (f : Ω → Z) (w : Ω → W) (φ : W → Z) (h : ∀ ω ∈ p.support, f ω = φ (w ω)) :
    condEntropy p f w = 0 := by
  unfold condEntropy
  rw [entropy_congr_ae p w (fun ω => (f ω, w ω)) (fun c => (φ c, c)) Prod.snd
    (fun ω hω => by rw [h ω hω]) (fun _ _ => rfl), sub_self]

theorem condEntropy_map {Ω' Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω') (g : Ω' → Ω)
    (f : Ω → Z) (w : Ω → W) :
    condEntropy (p.map g) f w = condEntropy p (fun a => f (g a)) (fun a => w (g a)) := by
  unfold condEntropy; rw [entropy_map, entropy_map]

theorem condEntropy_eq_sum [Fintype Ω] {Z W : Type} [Fintype Z] [Fintype W] (p : PMF Ω)
    (f : Ω → Z) (w : Ω → W) :
    condEntropy p f w =
      ∑ c, prob p (fun ω => w ω = c) * entropy (condition p (fun ω => w ω = c)) f := by
  unfold condEntropy; rw [entropy_pair_eq_sum]; ring

theorem cmi_nonneg {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (p : PMF Ω)
    (x : Ω → X) (y : Ω → Y) (z : Ω → Z) : 0 ≤ cmi p x y z := by
  unfold cmi; linarith [condEntropy_anti p x z y]

theorem cmi_comm {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (p : PMF Ω)
    (x : Ω → X) (y : Ω → Y) (z : Ω → Z) : cmi p x y z = cmi p y x z := by
  unfold cmi condEntropy
  have e1 : entropy p (fun ω => (x ω, z ω, y ω)) = entropy p (fun ω => (y ω, z ω, x ω)) :=
    entropy_congr_ae p _ _ (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have e2 := entropy_pair_comm p x z
  have e3 := entropy_pair_comm p y z
  linarith

theorem cmi_le_condEntropy_left {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) : cmi p x y z ≤ condEntropy p x z := by
  unfold cmi; linarith [condEntropy_nonneg p x (fun a => (z a, y a))]

theorem cmi_le_condEntropy_right {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) : cmi p x y z ≤ condEntropy p y z := by
  rw [cmi_comm]; exact cmi_le_condEntropy_left p y x z

theorem cmi_le_entropy_right {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) : cmi p x y z ≤ entropy p y :=
  (cmi_le_condEntropy_right p x y z).trans (condEntropy_le_entropy p y z)

theorem cmi_map {Ω' X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (p : PMF Ω')
    (g : Ω' → Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) :
    cmi (p.map g) x y z = cmi p (fun a => x (g a)) (fun a => y (g a)) (fun a => z (g a)) := by
  unfold cmi; rw [condEntropy_map, condEntropy_map]

theorem cmi_congr_ae {X X' Y Y' Z Z' : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z'] (p : PMF Ω)
    (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (x' : Ω → X') (y' : Ω → Y') (z' : Ω → Z')
    (fx : X → X') (gx : X' → X) (fy : Y → Y') (gy : Y' → Y) (fz : Z → Z') (gz : Z' → Z)
    (hx1 : ∀ ω ∈ p.support, x' ω = fx (x ω)) (hx2 : ∀ ω ∈ p.support, x ω = gx (x' ω))
    (hy1 : ∀ ω ∈ p.support, y' ω = fy (y ω)) (hy2 : ∀ ω ∈ p.support, y ω = gy (y' ω))
    (hz1 : ∀ ω ∈ p.support, z' ω = fz (z ω)) (hz2 : ∀ ω ∈ p.support, z ω = gz (z' ω)) :
    cmi p x' y' z' = cmi p x y z := by
  unfold cmi condEntropy
  have e1 : entropy p (fun ω => (x' ω, z' ω)) = entropy p (fun ω => (x ω, z ω)) :=
    entropy_congr_ae p _ _ (fun t => (fx t.1, fz t.2)) (fun t => (gx t.1, gz t.2))
      (fun ω hω => by rw [hx1 ω hω, hz1 ω hω]) (fun ω hω => by rw [hx2 ω hω, hz2 ω hω])
  have e2 : entropy p z' = entropy p z := entropy_congr_ae p _ _ fz gz hz1 hz2
  have e3 : entropy p (fun ω => (x' ω, z' ω, y' ω)) = entropy p (fun ω => (x ω, z ω, y ω)) :=
    entropy_congr_ae p _ _ (fun t => (fx t.1, fz t.2.1, fy t.2.2))
      (fun t => (gx t.1, gz t.2.1, gy t.2.2))
      (fun ω hω => by rw [hx1 ω hω, hz1 ω hω, hy1 ω hω])
      (fun ω hω => by rw [hx2 ω hω, hz2 ω hω, hy2 ω hω])
  have e4 : entropy p (fun ω => (z' ω, y' ω)) = entropy p (fun ω => (z ω, y ω)) :=
    entropy_congr_ae p _ _ (fun t => (fz t.1, fy t.2)) (fun t => (gz t.1, gy t.2))
      (fun ω hω => by rw [hz1 ω hω, hy1 ω hω]) (fun ω hω => by rw [hz2 ω hω, hy2 ω hω])
  rw [e1, e2, e3, e4]

theorem cmi_chain {X Y Y' Z : Type} [Fintype X] [Fintype Y] [Fintype Y'] [Fintype Z]
    (p : PMF Ω) (x : Ω → X) (y : Ω → Y) (y' : Ω → Y') (z : Ω → Z) :
    cmi p x (fun ω => (y ω, y' ω)) z = cmi p x y z + cmi p x y' (fun ω => (z ω, y ω)) := by
  unfold cmi condEntropy
  have e1 : entropy p (fun ω => (x ω, z ω, y ω, y' ω)) =
      entropy p (fun ω => (x ω, (z ω, y ω), y' ω)) :=
    entropy_congr_ae p _ _ (fun s => (s.1, (s.2.1.1, (s.2.1.2, s.2.2))))
      (fun t => (t.1, ((t.2.1, t.2.2.1), t.2.2.2))) (fun _ _ => rfl) (fun _ _ => rfl)
  have e2 : entropy p (fun ω => (z ω, y ω, y' ω)) = entropy p (fun ω => ((z ω, y ω), y' ω)) :=
    entropy_congr_ae p _ _ (fun s => (s.1.1, (s.1.2, s.2))) (fun t => ((t.1, t.2.1), t.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [e1, e2]; ring

theorem cmi_chain_left {X X' Y Z : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (x : Ω → X) (x' : Ω → X') (y : Ω → Y) (z : Ω → Z) :
    cmi p (fun ω => (x ω, x' ω)) y z = cmi p x y z + cmi p x' y (fun ω => (z ω, x ω)) := by
  unfold cmi condEntropy
  have e1 : entropy p (fun ω => ((x ω, x' ω), z ω)) = entropy p (fun ω => (x' ω, z ω, x ω)) :=
    entropy_congr_ae p _ _ (fun s => ((s.2.2, s.1), s.2.1)) (fun t => (t.1.2, (t.2, t.1.1)))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have e2 : entropy p (fun ω => (x ω, z ω)) = entropy p (fun ω => (z ω, x ω)) :=
    entropy_pair_comm p x z
  have e3 : entropy p (fun ω => ((x ω, x' ω), z ω, y ω)) =
      entropy p (fun ω => (x' ω, (z ω, x ω), y ω)) :=
    entropy_congr_ae p _ _ (fun s => ((s.2.1.2, s.1), (s.2.1.1, s.2.2)))
      (fun t => (t.1.2, ((t.2.1, t.1.1), t.2.2))) (fun _ _ => rfl) (fun _ _ => rfl)
  have e4 : entropy p (fun ω => (x ω, z ω, y ω)) = entropy p (fun ω => ((z ω, x ω), y ω)) :=
    entropy_congr_ae p _ _ (fun s => (s.1.2, (s.1.1, s.2))) (fun t => ((t.2.1, t.1), t.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [e1, e3]; linarith

theorem cmi_eq_zero_of_ae_right {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (φ : Z → Y)
    (h : ∀ ω ∈ p.support, y ω = φ (z ω)) : cmi p x y z = 0 := by
  unfold cmi condEntropy
  have e1 : entropy p (fun ω => (x ω, z ω, y ω)) = entropy p (fun ω => (x ω, z ω)) :=
    entropy_congr_ae p _ _ (fun t => (t.1, t.2, φ t.2)) (fun t => (t.1, t.2.1))
      (fun ω hω => by rw [h ω hω]) (fun _ _ => rfl)
  have e2 : entropy p (fun ω => (z ω, y ω)) = entropy p z :=
    entropy_congr_ae p _ _ (fun t => (t, φ t)) Prod.fst (fun ω hω => by rw [h ω hω])
      (fun _ _ => rfl)
  rw [e1, e2]; ring

theorem cmi_eq_zero_of_ae_left {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (p : PMF Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (φ : Z → X)
    (h : ∀ ω ∈ p.support, x ω = φ (z ω)) : cmi p x y z = 0 := by
  unfold cmi
  rw [condEntropy_eq_zero_of_ae p x z φ h,
    condEntropy_eq_zero_of_ae p x (fun a => (z a, y a)) (fun t => φ t.1) h, sub_self]

theorem cmi_eq_zero_of_condIndep [Fintype Ω] {X Y Z : Type} [Fintype X] [Fintype Y]
    [Fintype Z] (p : PMF Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z)
    (h : ∀ a b c, prob p (fun ω => x ω = a ∧ y ω = b ∧ z ω = c) * prob p (fun ω => z ω = c) =
      prob p (fun ω => x ω = a ∧ z ω = c) * prob p (fun ω => y ω = b ∧ z ω = c)) :
    cmi p x y z = 0 := by
  unfold cmi condEntropy
  simp only [entropy_eq_sum_base, map_toReal_eq_prob]
  have key : ∀ a, (p a).toReal * (Real.logb 2 (prob p (fun ω => (x ω, z ω) = (x a, z a))) +
      Real.logb 2 (prob p (fun ω => (z ω, y ω) = (z a, y a)))) =
      (p a).toReal * (Real.logb 2 (prob p (fun ω => (x ω, z ω, y ω) = (x a, z a, y a))) +
      Real.logb 2 (prob p (fun ω => z ω = z a))) := by
    intro a
    rcases (pmf_toReal_nonneg p a).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have pos : ∀ {T : Type} (F : Ω → T), 0 < prob p (fun ω => F ω = F a) := by
      intro T F
      exact (prob_pos_iff p _).2 ⟨a, (mem_support_iff_toReal_pos p a).2 h0, rfl⟩
    have c1 : prob p (fun ω => (x ω, z ω) = (x a, z a)) = prob p (fun ω => x ω = x a ∧ z ω = z a) :=
      prob_congr p fun ω _ => Prod.ext_iff
    have c2 : prob p (fun ω => (z ω, y ω) = (z a, y a)) = prob p (fun ω => y ω = y a ∧ z ω = z a) :=
      prob_congr p fun ω _ => by simp [Prod.ext_iff, and_comm]
    have c3 : prob p (fun ω => (x ω, z ω, y ω) = (x a, z a, y a)) =
        prob p (fun ω => x ω = x a ∧ y ω = y a ∧ z ω = z a) :=
      prob_congr p fun ω _ => by simp only [Prod.ext_iff]; tauto
    have p1 := pos (fun ω => (x ω, z ω))
    have p2 := pos (fun ω => (z ω, y ω))
    have p3 := pos (fun ω => (x ω, z ω, y ω))
    have p4 := pos z
    congr 1
    rw [← Real.logb_mul p1.ne' p2.ne', ← Real.logb_mul p3.ne' p4.ne', c1, c2, c3, h]
  have hs := Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => key a)
  simp only [mul_add, Finset.sum_add_distrib] at hs
  linarith

theorem cmi_eq_sum [Fintype Ω] {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype W] (p : PMF Ω) (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (w : Ω → W) :
    cmi p x y (fun ω => (z ω, w ω)) =
      ∑ c, prob p (fun ω => w ω = c) * cmi (condition p (fun ω => w ω = c)) x y z := by
  unfold cmi condEntropy
  have e1 : entropy p (fun ω => (x ω, z ω, w ω)) = entropy p (fun ω => ((x ω, z ω), w ω)) :=
    entropy_congr_ae p _ _ (fun s => (s.1.1, (s.1.2, s.2))) (fun t => ((t.1, t.2.1), t.2.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have e2 : entropy p (fun ω => (x ω, (z ω, w ω), y ω)) =
      entropy p (fun ω => ((x ω, z ω, y ω), w ω)) :=
    entropy_congr_ae p _ _ (fun s => (s.1.1, ((s.1.2.1, s.2), s.1.2.2)))
      (fun t => ((t.1, (t.2.1.1, t.2.2)), t.2.1.2)) (fun _ _ => rfl) (fun _ _ => rfl)
  have e3 : entropy p (fun ω => ((z ω, w ω), y ω)) = entropy p (fun ω => ((z ω, y ω), w ω)) :=
    entropy_congr_ae p _ _ (fun t => ((t.1.1, t.2), t.1.2)) (fun t => ((t.1.1, t.2), t.1.2))
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [e1, e2, e3, entropy_pair_eq_sum p (fun ω => (x ω, z ω)) w, entropy_pair_eq_sum p z w,
    entropy_pair_eq_sum p (fun ω => (x ω, z ω, y ω)) w,
    entropy_pair_eq_sum p (fun ω => (z ω, y ω)) w]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem cmi_unit_cond {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (p : PMF Ω)
    (x : Ω → X) (y : Ω → Y) (c : Z) :
    cmi p x y (fun _ => c) = cmi p x y (fun _ => ()) :=
  cmi_congr_ae p x y (fun _ => ()) x y (fun _ => c) id id id id (fun _ => c) (fun _ => ())
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)

end CMI
end CommThresholdPR.StrongConverse


