-- Prove2me | solution 1 for BayesOptStop.Scheme.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:15:21.582647+00:00
-- url     : https://prove2.me/submissions/33b258d9-59b3-47b1-a6c4-34c3317412c3

import Mathlib
import Definitions.hex_78.hex_97.Def_BayesOptStop_Scheme_Martingale
import Definitions.hex_fc.hex_5a.Def_BayesOptStop_Scheme_Improvement
import Theorems.hex_49.hex_ea.Thm_BayesOptStop_Scheme_lemma_2
import Definitions.hex_62.hex_08.Def_BayesOptStop_Scheme_Algorithms

section
namespace BayesOptStop.Scheme.Instance

variable {K m n : ℕ} (I : Instance K m n)

lemma l2_agree_refl (t : ℕ) (ω : Fin n → Fin m) : I.Agree t ω ω := fun _ _ => rfl
lemma l2_agree_symm {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') : I.Agree t ω' ω :=
  fun s hs => (h s hs).symm
lemma l2_agree_trans {t : ℕ} {ω ω' ω'' : Fin n → Fin m} (h : I.Agree t ω ω') (h' : I.Agree t ω' ω'') :
    I.Agree t ω ω'' := fun s hs => (h s hs).trans (h' s hs)
lemma l2_agree_mono {t t' : ℕ} (h : t ≤ t') {ω ω' : Fin n → Fin m} (h' : I.Agree t' ω ω') :
    I.Agree t ω ω' := fun s hs => h' s (lt_of_lt_of_le hs h)

lemma l2_prob_nonneg (hI : I.Valid) (ω : Fin n → Fin m) : 0 ≤ I.prob ω := by
  obtain ⟨_, h2, _, h4, _⟩ := hI
  exact Finset.sum_nonneg fun h _ => mul_nonneg (h2 h) (h4 h ω)

open Classical in
lemma l2_cell_eq {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') :
    Finset.univ.filter (I.Agree t ω) = Finset.univ.filter (I.Agree t ω') := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hx => I.l2_agree_trans (I.l2_agree_symm h) hx, fun hx => I.l2_agree_trans h hx⟩

open Classical in
lemma l2_cylProb_eq {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') :
    I.cylProb t ω = I.cylProb t ω' := by
  unfold Instance.cylProb; rw [I.l2_cell_eq h]

open Classical in
lemma l2_condExp_measurable (f : (Fin n → Fin m) → ℝ) (t : ℕ) : I.Measurable_t t (I.condExp f t) := by
  intro ω ω' h
  unfold Instance.condExp
  rw [I.l2_cell_eq h, I.l2_cylProb_eq h]

open Classical in
lemma l2_prob_le_cylProb (hI : I.Valid) (t : ℕ) (ω : Fin n → Fin m) : I.prob ω ≤ I.cylProb t ω := by
  unfold Instance.cylProb
  exact Finset.single_le_sum (f := I.prob) (fun x _ => I.l2_prob_nonneg hI x)
    (by simp [I.l2_agree_refl])

open Classical in
lemma l2_tower (hI : I.Valid) (f : (Fin n → Fin m) → ℝ) (t : ℕ) (ω : Fin n → Fin m) :
    I.condExp (I.condExp f (t + 1)) t ω = I.condExp f t ω := by
  unfold Instance.condExp
  congr 1
  have step : ∀ a ∈ Finset.univ.filter (I.Agree t ω),
      I.prob a * ((∑ b ∈ Finset.univ.filter (I.Agree (t + 1) a), I.prob b * f b) /
        I.cylProb (t + 1) a) =
      ∑ b ∈ Finset.univ.filter (I.Agree (t + 1) a),
        I.prob a * (I.prob b * f b) / I.cylProb (t + 1) a := by
    intro a _
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  rw [Finset.sum_congr rfl step]
  rw [Finset.sum_comm' (t' := Finset.univ.filter (I.Agree t ω))
    (s' := fun b => Finset.univ.filter (I.Agree (t + 1) b))]
  · refine Finset.sum_congr rfl fun b hb => ?_
    have hC : ∀ a ∈ Finset.univ.filter (I.Agree (t + 1) b),
        I.prob a * (I.prob b * f b) / I.cylProb (t + 1) a =
        I.prob a * (I.prob b * f b) / I.cylProb (t + 1) b := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [I.l2_cylProb_eq ha]
    rw [Finset.sum_congr rfl hC, ← Finset.sum_div, ← Finset.sum_mul]
    have : ∑ a ∈ Finset.univ.filter (I.Agree (t + 1) b), I.prob a = I.cylProb (t + 1) b := rfl
    rw [this]
    by_cases h0 : I.cylProb (t + 1) b = 0
    · have : I.prob b = 0 :=
        le_antisymm (h0 ▸ I.l2_prob_le_cylProb hI (t + 1) b) (I.l2_prob_nonneg hI b)
      simp [this]
    · field_simp
  · intro a b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨I.l2_agree_symm h2, I.l2_agree_trans h1 (I.l2_agree_mono (Nat.le_succ t) h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨I.l2_agree_trans h2 (I.l2_agree_mono (Nat.le_succ t) h1), I.l2_agree_symm h1⟩

lemma l2_fold_ge (f : Fin n → ℝ) (s : Fin n) : f s ≤ Finset.univ.fold max 0 f :=
  (Finset.le_fold_max _).2 (Or.inr ⟨s, Finset.mem_univ s, le_rfl⟩)

lemma l2_fold_nonneg (f : Fin n → ℝ) : 0 ≤ Finset.univ.fold max 0 f :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

lemma l2_X_nonneg (hI : I.Valid) (s : Fin n) (ω : Fin n → Fin m) : 0 ≤ I.X s ω := hI.1 _

end BayesOptStop.Scheme.Instance

namespace BayesOptStop.Scheme

end BayesOptStop.Scheme
end

section
namespace BayesOptStop.Scheme.Instance

variable {K m n : ℕ} (I : Instance K m n)

lemma c4_X_congr {t : ℕ} {ω ω' : Fin n → Fin m} (h : I.Agree t ω ω') (s : Fin n)
    (hs : s.val < t) : I.X s ω = I.X s ω' := by
  unfold Instance.X; exact h s hs

lemma c4_pathMax_meas : I.Measurable_t n I.pathMax := by
  intro ω ω' h
  unfold Instance.pathMax
  congr 1
  funext s
  exact I.c4_X_congr h s s.2

lemma c4_Mseq_meas (α₀ : ℝ) (ℓ : ℕ) : I.Measurable_t n (I.Mseq α₀ ℓ) := by
  induction ℓ with
  | zero => exact I.c4_pathMax_meas
  | succ ℓ ih =>
    intro ω ω' h
    have h1 : ∀ ω, I.Mseq α₀ (ℓ + 1) ω =
        I.Mseq α₀ ℓ ω * max (I.ratioMax (I.doob (I.Mseq α₀ ℓ)) ω) (alphaSeq α₀ ℓ) := fun _ => rfl
    rw [h1, h1, ih ω ω' h]
    congr 2
    unfold Instance.ratioMax
    congr 1
    funext s
    rw [I.c4_X_congr h s s.2]
    have := I.l2_condExp_measurable (I.Mseq α₀ ℓ) (s.val + 1) ω ω'
      (I.l2_agree_mono (Nat.succ_le_of_lt s.2) h)
    unfold Instance.doob
    rw [this]

open Classical in
lemma c4_cert0 (hI : I.Valid) : I.IsDualCertificate I.pathMax := by
  refine ⟨I.c4_pathMax_meas, ⟨fun t _ _ => I.l2_condExp_measurable _ t,
    fun t _ _ ω _ => I.l2_tower hI _ t ω⟩, ?_⟩
  intro s ω hω
  have hC : 0 < I.cylProb (s.val + 1) ω := lt_of_lt_of_le hω (I.l2_prob_le_cylProb hI _ ω)
  show I.X s ω ≤ I.condExp I.pathMax (s.val + 1) ω
  unfold Instance.condExp
  rw [le_div_iff₀ hC]
  unfold Instance.cylProb
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω' h => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  have hX : I.X s ω = I.X s ω' := I.c4_X_congr h s (Nat.lt_succ_self _)
  have hpm : I.X s ω' ≤ I.pathMax ω' := Instance.l2_fold_ge (fun s : Fin n => I.X s ω') s
  rw [hX]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hpm (I.l2_prob_nonneg hI ω')

lemma c4_cert (hI : I.Valid) (hS : I.Standing) (α₀ : ℝ) (ℓ : ℕ) :
    I.IsDualCertificate (I.Mseq α₀ ℓ) := by
  induction ℓ with
  | zero => exact I.c4_cert0 hI
  | succ ℓ ih =>
    exact ⟨I.c4_Mseq_meas α₀ (ℓ + 1), lemma_2 I hI hS (I.Mseq α₀ ℓ) ih (alphaSeq α₀ ℓ)⟩

lemma c4_alpha (a : ℝ) (h0 : 0 < a) (h1 : a ≤ 1) (q : ℕ) : 0 < alphaSeq a q ∧ alphaSeq a q ≤ 1 := by
  induction q with
  | zero => exact ⟨h0, h1⟩
  | succ q ih =>
    obtain ⟨p0, p1⟩ := ih
    show 0 < 1 / (1 + Real.log (1 / alphaSeq a q)) ∧ 1 / (1 + Real.log (1 / alphaSeq a q)) ≤ 1
    have : 0 ≤ Real.log (1 / alphaSeq a q) := Real.log_nonneg (by rw [le_div_iff₀ p0]; linarith)
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

lemma c4_rho_le_one (hI : I.Valid) (hS : I.Standing) (α₀ : ℝ) (ℓ : ℕ) (ω : Fin n → Fin m)
    (hω : 0 < I.prob ω) : I.rhoSeq α₀ ℓ ω ≤ 1 := by
  unfold Instance.rhoSeq Instance.ratioMax
  rw [Finset.fold_max_le]
  refine ⟨zero_le_one, fun s _ => ?_⟩
  have h := (I.c4_cert hI hS α₀ ℓ).2.2 s ω hω
  have hx := I.l2_X_nonneg hI s ω
  change I.X s ω ≤ I.Zseq α₀ ℓ (s.val + 1) ω at h
  rcases (lt_or_eq_of_le (le_trans hx h)) with hz | hz
  · rw [div_le_one hz]; exact h
  · change I.X s ω / I.Zseq α₀ ℓ (s.val + 1) ω ≤ 1
    rw [← hz]; simp

end BayesOptStop.Scheme.Instance
end

section
set_option maxHeartbeats 1000000

open MeasureTheory
open BayesOptStop BayesOptStop.Scheme

namespace BayesOptStop.Scheme.Dev.L5

open BayesOptStop.Scheme.Instance

variable {K m n : ℕ} (I : Instance K m n)

/-- Optional-stopping identity: a function of the history `h_t` cannot tell `Z_t` from `M`. -/
lemma sum_condExp (hI : I.Valid) (M g : (Fin n → Fin m) → ℝ) (t : ℕ)
    (hg : ∀ ω ω', I.Agree t ω ω' → g ω = g ω') :
    ∑ ω, I.prob ω * g ω * I.condExp M t ω = ∑ ω, I.prob ω * g ω * M ω := by
  classical
  have step : ∀ a, I.prob a * g a * I.condExp M t a =
      ∑ b ∈ Finset.univ.filter (I.Agree t a), I.prob a * g a * (I.prob b * M b) / I.cylProb t a := by
    intro a
    unfold Instance.condExp
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  rw [Finset.sum_congr rfl (fun a _ => step a)]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun b => Finset.univ.filter (I.Agree t b))]
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hC : ∀ a ∈ Finset.univ.filter (I.Agree t b),
        I.prob a * g a * (I.prob b * M b) / I.cylProb t a =
        I.prob a * (g b * (I.prob b * M b)) / I.cylProb t b := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [I.l2_cylProb_eq ha, hg b a ha]; ring
    rw [Finset.sum_congr rfl hC, ← Finset.sum_div, ← Finset.sum_mul]
    have : ∑ a ∈ Finset.univ.filter (I.Agree t b), I.prob a = I.cylProb t b := rfl
    rw [this]
    by_cases h0 : I.cylProb t b = 0
    · have : I.prob b = 0 :=
        le_antisymm (h0 ▸ I.l2_prob_le_cylProb hI t b) (I.l2_prob_nonneg hI b)
      simp [this]
    · field_simp
  · intro a b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h => I.l2_agree_symm h, fun h => I.l2_agree_symm h⟩

lemma M_nonneg (hI : I.Valid) (α : ℝ) (h0 : 0 < α) (h1 : α ≤ 1) (j : ℕ) (ω : Fin n → Fin m) :
    0 ≤ I.Mseq α j ω := by
  induction j with
  | zero => exact Instance.l2_fold_nonneg _
  | succ j ih =>
    show 0 ≤ I.Mseq α j ω * max (I.ratioMax (I.doob (I.Mseq α j)) ω) (alphaSeq α j)
    exact mul_nonneg ih (le_trans (Instance.c4_alpha α h0 h1 j).1.le (le_max_right _ _))

lemma expect_M_nonneg (hI : I.Valid) (α : ℝ) (h0 : 0 < α) (h1 : α ≤ 1) (j : ℕ) :
    0 ≤ I.expect (I.Mseq α j) :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (I.l2_prob_nonneg hI ω) (M_nonneg I hI α h0 h1 j ω)

lemma expect_doob (hI : I.Valid) (M : (Fin n → Fin m) → ℝ) (t : ℕ) :
    I.expect (I.doob M t) = I.expect M := by
  have := sum_condExp I hI M (fun _ => 1) t (fun _ _ _ => rfl)
  simpa [Instance.expect, Instance.doob] using this

lemma ON_le (hI : I.Valid) (M : (Fin n → Fin m) → ℝ) (hM : I.IsDualCertificate M)
    (h0 : 0 ≤ I.expect M) : I.ON ≤ I.expect M := by
  unfold Instance.ON
  refine Real.iSup_le (fun ⟨τ, hτ⟩ => ?_) h0
  have h1 : I.expect (fun ω => I.X (τ ω) ω) ≤
      ∑ s : Fin n, ∑ ω, I.prob ω * (if τ ω = s then 1 else 0) * I.condExp M (s.val + 1) ω := by
    unfold Instance.expect
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [Finset.sum_eq_single (τ ω)]
    · rw [if_pos rfl, mul_one]
      rcases (I.l2_prob_nonneg hI ω).eq_or_lt with h | h
      · rw [← h]; simp
      · exact mul_le_mul_of_nonneg_left (hM.2.2 (τ ω) ω h) h.le
    · intro s _ hs
      rw [if_neg (Ne.symm hs)]; ring
    · simp
  refine h1.trans (le_of_eq ?_)
  have h2 : ∀ s : Fin n, ∑ ω, I.prob ω * (if τ ω = s then (1:ℝ) else 0) * I.condExp M (s.val + 1) ω =
      ∑ ω, I.prob ω * (if τ ω = s then (1:ℝ) else 0) * M ω := by
    intro s
    refine sum_condExp I hI M _ _ (fun ω ω' h => ?_)
    have : τ ω = s ↔ τ ω' = s :=
      ⟨fun e => hτ ω ω' s e h, fun e => hτ ω' ω s e (I.l2_agree_symm h)⟩
    simp only [this]
  rw [Finset.sum_congr rfl (fun s _ => h2 s), Finset.sum_comm]
  unfold Instance.expect
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (τ ω)]
  · simp
  · intro s _ hs; rw [if_neg (Ne.symm hs)]; ring
  · simp

/-! ### The threshold rule -/

variable (E : Estimator m n)

def cond (Q : ℝ) (seeds : Fin n → E.Seed) (ω : Fin n → Fin m) (k : ℕ) : Prop :=
  ∃ hk : k < n, Q * E.est (seeds ⟨k, hk⟩) (k + 1) ω ≤ I.X ⟨k, hk⟩ ω

lemma thr_eq_iff (Q : ℝ) (seeds : Fin n → E.Seed) (ω : Fin n → Fin m) (k : ℕ) (hk : k < n) :
    I.thresholdStop E Q seeds ω = k ↔ cond I E Q seeds ω k ∧ ∀ i < k, ¬ cond I E Q seeds ω i := by
  classical
  unfold Instance.thresholdStop
  split
  · rename_i h
    rw [Nat.find_eq_iff]; rfl
  · rename_i h
    constructor
    · intro e; omega
    · rintro ⟨h1, _⟩; exact absurd ⟨k, h1⟩ h

lemma thr_le (Q : ℝ) (seeds : Fin n → E.Seed) (ω : Fin n → Fin m) :
    I.thresholdStop E Q seeds ω ≤ n := by
  classical
  unfold Instance.thresholdStop
  split
  · rename_i h
    obtain ⟨hk, _⟩ := Nat.find_spec h
    exact hk.le
  · exact le_rfl

lemma thr_lt_of (Q : ℝ) (seeds : Fin n → E.Seed) (ω : Fin n → Fin m) (k : ℕ)
    (h : cond I E Q seeds ω k) : I.thresholdStop E Q seeds ω < n := by
  classical
  unfold Instance.thresholdStop
  split
  · rename_i h'
    obtain ⟨hk, _⟩ := Nat.find_spec h'
    exact hk
  · rename_i h'
    exact absurd ⟨k, h⟩ h'

lemma thr_measurable (hm : ∀ t ω, Measurable fun e => E.est e t ω) (ω : Fin n → Fin m) :
    Measurable fun p : ℝ × (Fin n → E.Seed) => I.thresholdStop E p.1 p.2 ω := by
  have hc : ∀ k, MeasurableSet {p : ℝ × (Fin n → E.Seed) | cond I E p.1 p.2 ω k} := by
    intro k
    by_cases hk : k < n
    · have : {p : ℝ × (Fin n → E.Seed) | cond I E p.1 p.2 ω k} =
          {p | p.1 * E.est (p.2 ⟨k, hk⟩) (k + 1) ω ≤ I.X ⟨k, hk⟩ ω} := by
        ext p; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hk, h⟩⟩
      rw [this]
      exact measurableSet_le (measurable_fst.mul
        ((hm (k+1) ω).comp ((measurable_pi_apply _).comp measurable_snd))) measurable_const
    · have : {p : ℝ × (Fin n → E.Seed) | cond I E p.1 p.2 ω k} = ∅ := by
        ext p; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h, _⟩; exact hk h
      rw [this]; exact MeasurableSet.empty
  refine measurable_to_countable' fun k => ?_
  rcases lt_trichotomy k n with hk | hk | hk
  · have : (fun p : ℝ × (Fin n → E.Seed) => I.thresholdStop E p.1 p.2 ω) ⁻¹' {k} =
        {p | cond I E p.1 p.2 ω k} ∩ ⋂ i ∈ Finset.range k, {p | cond I E p.1 p.2 ω i}ᶜ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff]
      exact thr_eq_iff I E p.1 p.2 ω k hk
    rw [this]
    exact (hc k).inter (MeasurableSet.biInter (Finset.range k).countable_toSet
      fun i _ => (hc i).compl)
  · have : (fun p : ℝ × (Fin n → E.Seed) => I.thresholdStop E p.1 p.2 ω) ⁻¹' {k} =
        ⋂ i ∈ Finset.range n, {p | cond I E p.1 p.2 ω i}ᶜ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_range,
        Set.mem_compl_iff, Set.mem_setOf_eq]
      constructor
      · intro e i _ hci
        have := thr_lt_of I E p.1 p.2 ω i hci
        omega
      · intro h
        rcases (thr_le I E p.1 p.2 ω).eq_or_lt with e | e
        · omega
        · have := ((thr_eq_iff I E p.1 p.2 ω _ e).1 rfl).1
          exact absurd this (h _ e)
    rw [this]
    exact MeasurableSet.biInter (Finset.range n).countable_toSet fun i _ => (hc i).compl
  · have : (fun p : ℝ × (Fin n → E.Seed) => I.thresholdStop E p.1 p.2 ω) ⁻¹' {k} = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      have := thr_le I E p.1 p.2 ω
      omega
    rw [this]; exact MeasurableSet.empty

lemma payoff_measurable {Ω : Type*} [MeasurableSpace Ω] (τ : Ω → ℕ) (hτ : Measurable τ)
    (ω : Fin n → Fin m) : Measurable fun u => I.payoff (τ u) ω :=
  (measurable_from_top (f := fun k => I.payoff k ω)).comp hτ

lemma payoff_nonneg (hI : I.Valid) (k : ℕ) (ω : Fin n → Fin m) : 0 ≤ I.payoff k ω := by
  unfold Instance.payoff
  split
  · exact I.l2_X_nonneg hI _ _
  · exact le_rfl

lemma payoff_le (hI : I.Valid) (k : ℕ) (ω : Fin n → Fin m) : I.payoff k ω ≤ ∑ q, I.v q := by
  unfold Instance.payoff
  split
  · exact Finset.single_le_sum (fun q _ => hI.1 q) (Finset.mem_univ _)
  · exact Finset.sum_nonneg (fun q _ => hI.1 q)

lemma payoff_integrable (hI : I.Valid) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (τ : Ω → ℕ) (hτ : Measurable τ) (ω : Fin n → Fin m) :
    Integrable (fun u => I.payoff (τ u) ω) μ := by
  refine Integrable.of_bound (payoff_measurable I τ hτ ω).aestronglyMeasurable (∑ q, I.v q) ?_
  refine Filter.Eventually.of_forall fun u => ?_
  rw [Real.norm_of_nonneg (payoff_nonneg I hI _ _)]
  exact payoff_le I hI _ _

lemma sum_payoff_integrable (hI : I.Valid) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (τ : Ω → (Fin n → Fin m) → ℕ) (hτ : ∀ ω, Measurable fun u => τ u ω) :
    Integrable (fun u => ∑ ω, I.prob ω * I.payoff (τ u ω) ω) μ :=
  integrable_finsetSum _ fun ω _ =>
    (payoff_integrable I hI μ _ (hτ ω) ω).const_mul _

lemma alg2_measurable {j : ℕ} (A : Policy m n) (hA : ∀ ω, Measurable fun u => A.stop u ω) (α : ℝ)
    (Es : ℕ → Estimator m n) (hE : ∀ ℓ, ℓ < j → ∀ t ω, Measurable fun e => (Es ℓ).est e t ω) :
    ∀ ω, Measurable fun u => (I.alg2 A α Es j).stop u ω := by
  induction j with
  | zero => exact hA
  | succ j ih =>
    intro ω
    have ihj := ih (fun ℓ hℓ => hE ℓ (by omega))
    show Measurable fun u : ℝ × ℝ × (Fin n → (Es j).Seed) × (I.alg2 A α Es j).Seed =>
      if u.1 < 1 / (1 + Real.log (1 / alphaSeq α j)) then (I.alg2 A α Es j).stop u.2.2.2 ω
      else I.thresholdStop (Es j) ((alphaSeq α j) ^ u.2.1) u.2.2.1 ω
    refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ ?_
    · exact (ihj ω).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    · have h1 : Measurable fun v : ℝ => (alphaSeq α j) ^ v := by
        fun_prop
      have h2 : Measurable fun u : ℝ × ℝ × (Fin n → (Es j).Seed) × (I.alg2 A α Es j).Seed =>
          (((alphaSeq α j) ^ u.2.1, u.2.2.1) : ℝ × (Fin n → (Es j).Seed)) :=
        Measurable.prodMk (h1.comp (measurable_fst.comp measurable_snd))
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
      exact (thr_measurable I (Es j) (hE j (by omega)) ω).comp h2

/-! ### Uniform integrals -/

lemma unif_ite (γ c d : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∫ x, (if x < γ then c else d) ∂unif01 = γ * c + (1 - γ) * d := by
  have hs : MeasurableSet (Set.Iio γ) := measurableSet_Iio
  have e : (fun x : ℝ => if x < γ then c else d) =
      fun x => (Set.Iio γ).indicator (fun _ => c - d) x + d := by
    funext x
    by_cases h : x < γ <;> simp [h]
  rw [e, integral_add ((integrable_const _).indicator hs) (integrable_const _),
    integral_indicator_const _ hs, integral_const]
  have : unif01.real (Set.Iio γ) = γ := by
    unfold unif01
    rw [measureReal_restrict_apply hs]
    have : Set.Iio γ ∩ Set.Ioo (0:ℝ) 1 = Set.Ioo 0 γ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · rintro ⟨a, b, _⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, lt_of_lt_of_le b h1⟩
    rw [this, Real.volume_real_Ioo_of_le h0, sub_zero]
  rw [this]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- `∫_0^1 α^v 1{α^v ≤ ρ} dv = (ρ - α)^+ / ln(1/α)`. -/
lemma unif_rpow (α ρ : ℝ) (h0 : 0 < α) (h1 : α < 1) (hρ : ρ ≤ 1) :
    ∫ v, (if α ^ v ≤ ρ then α ^ v else 0) ∂unif01 = max (ρ - α) 0 / Real.log (1 / α) := by
  have hL : 0 < Real.log (1 / α) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  have hlα : Real.log α = - Real.log (1 / α) := by rw [one_div, Real.log_inv, neg_neg]
  have hlt : Real.log α < 0 := by linarith
  unfold unif01
  rcases le_or_gt ρ α with h | h
  · rw [max_eq_right (by linarith), zero_div]
    refine integral_eq_zero_of_ae ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun v hv => ?_)
    have : α < α ^ v := by
      have := Real.rpow_lt_rpow_of_exponent_gt h0 h1 hv.2
      rwa [Real.rpow_one] at this
    show (if α ^ v ≤ ρ then α ^ v else 0) = 0
    rw [if_neg]; linarith
  · rw [max_eq_left (by linarith)]
    have hρ0 : 0 < ρ := lt_trans h0 h
    set v0 := Real.log ρ / Real.log α with hv0
    have hv00 : 0 ≤ v0 := div_nonneg_of_nonpos (Real.log_nonpos hρ0.le hρ) hlt.le
    have hv01 : v0 ≤ 1 := by
      rw [hv0, div_le_one_of_neg hlt]
      exact Real.log_le_log h0 h.le
    have hiff : ∀ v : ℝ, α ^ v ≤ ρ ↔ v0 ≤ v := by
      intro v
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 v) hρ0, Real.log_rpow h0, hv0,
        div_le_iff_of_neg hlt]
    have e : (fun v : ℝ => if α ^ v ≤ ρ then α ^ v else 0) =
        (Set.Ici v0).indicator (fun v => α ^ v) := by
      funext v
      simp only [Set.indicator, Set.mem_Ici, hiff]
    rw [e, setIntegral_indicator measurableSet_Ici]
    have hae : (Set.Ioo (0:ℝ) 1 ∩ Set.Ici v0 : Set ℝ) =ᵐ[volume] (Set.Ioc v0 1 : Set ℝ) := by
      have a : (Set.Ioo (0:ℝ) 1 : Set ℝ) =ᵐ[volume] (Set.Ioc (0:ℝ) 1 : Set ℝ) := Ioo_ae_eq_Ioc
      have b : (Set.Ici v0 : Set ℝ) =ᵐ[volume] (Set.Ioi v0 : Set ℝ) := Ioi_ae_eq_Ici.symm
      have c : Set.Ioc (0:ℝ) 1 ∩ Set.Ioi v0 = Set.Ioc v0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h2, h3⟩; exact ⟨⟨lt_of_le_of_lt hv00 h2, h3⟩, h2⟩
      rw [← c]
      exact a.inter b
    rw [setIntegral_congr_set hae, ← intervalIntegral.integral_of_le hv01]
    have hd : ∀ x ∈ Set.uIcc v0 1, HasDerivAt (fun v => α ^ v / Real.log α) (α ^ x) x := by
      intro x _
      have := ((Real.hasStrictDerivAt_const_rpow h0 x).hasDerivAt).div_const (Real.log α)
      rwa [mul_div_assoc, div_self hlt.ne, mul_one] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (Real.continuous_const_rpow h0.ne') _ _)]
    have : α ^ v0 = ρ := by
      rw [Real.rpow_def_of_pos h0, hv0, mul_div_cancel₀ _ hlt.ne, Real.exp_log hρ0]
    rw [Real.rpow_one, this, hlα]
    field_simp
    ring

/-! ### The improvement step -/

def acc (Z : ℕ → (Fin n → Fin m) → ℝ) (β : ℝ) (e : E.Seed) (k : ℕ) (ω : Fin n → Fin m) : Prop :=
  (1 - β) * Z (k + 1) ω ≤ E.est e (k + 1) ω ∧ E.est e (k + 1) ω ≤ Z (k + 1) ω

lemma est_all (hI : I.Valid) (Z : ℕ → (Fin n → Fin m) → ℝ) (β : ℝ) (hβ : 0 < β)
    (hZm : ∀ t ω, Measurable fun e => E.est e t ω)
    (hZ : ∀ t, 1 ≤ t → t ≤ n → ∀ ω, 0 < I.cylProb t ω →
      1 - β / n ≤ E.law.real {e | (1 - β) * Z t ω ≤ E.est e t ω ∧ E.est e t ω ≤ Z t ω})
    (ω : Fin n → Fin m) (hω : 0 < I.prob ω) :
    MeasurableSet {s : Fin n → E.Seed | ∀ k : Fin n, acc E Z β (s k) k.val ω} ∧
    1 - β ≤ (Measure.pi fun _ : Fin n => E.law).real
      {s : Fin n → E.Seed | ∀ k : Fin n, acc E Z β (s k) k.val ω} := by
  set μ := (Measure.pi fun _ : Fin n => E.law) with hμ
  have hS : ∀ k : Fin n, MeasurableSet {e | acc E Z β e k.val ω} := by
    intro k
    exact (measurableSet_le measurable_const (hZm _ _)).inter
      (measurableSet_le (hZm _ _) measurable_const)
  have hm : MeasurableSet {s : Fin n → E.Seed | ∀ k : Fin n, acc E Z β (s k) k.val ω} := by
    have : {s : Fin n → E.Seed | ∀ k : Fin n, acc E Z β (s k) k.val ω} =
        ⋂ k : Fin n, (fun s => s k) ⁻¹' {e | acc E Z β e k.val ω} := by
      ext s; simp
    rw [this]
    exact MeasurableSet.iInter fun k => (measurable_pi_apply k) (hS k)
  refine ⟨hm, ?_⟩
  have hc : μ.real {s : Fin n → E.Seed | ∀ k : Fin n, acc E Z β (s k) k.val ω}ᶜ ≤ β := by
    have : {s : Fin n → E.Seed | ∀ k : Fin n, acc E Z β (s k) k.val ω}ᶜ =
        ⋃ k ∈ (Finset.univ : Finset (Fin n)), (fun s => s k) ⁻¹' {e | acc E Z β e k.val ω}ᶜ := by
      ext s; simp
    rw [this]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hk : ∀ k : Fin n, μ.real ((fun s => s k) ⁻¹' {e | acc E Z β e k.val ω}ᶜ) ≤ β / n := by
      intro k
      have hp := measurePreserving_eval (fun _ : Fin n => E.law) k
      have e1 : μ.real ((fun s => s k) ⁻¹' {e | acc E Z β e k.val ω}ᶜ) =
          E.law.real {e | acc E Z β e k.val ω}ᶜ := by
        unfold Measure.real
        rw [hμ, ← hp.measure_preimage (hS k).compl.nullMeasurableSet]
      rw [e1, probReal_compl_eq_one_sub (hS k)]
      have hC : 0 < I.cylProb (k.val + 1) ω :=
        lt_of_lt_of_le hω (I.l2_prob_le_cylProb hI _ ω)
      have := hZ (k.val + 1) (by omega) k.2 ω hC
      have e2 : {e | acc E Z β e k.val ω} =
          {e | (1 - β) * Z (k.val+1) ω ≤ E.est e (k.val+1) ω ∧ E.est e (k.val+1) ω ≤ Z (k.val+1) ω} :=
        rfl
      rw [e2]; linarith
    refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hn : n = 0
    · simp [hn]; exact hβ.le
    · rw [mul_div_cancel₀]; exact_mod_cast hn
  rw [probReal_compl_eq_one_sub hm] at hc
  linarith

/-- Pointwise (in the seeds and the cutoff) lower bound for the threshold rule. -/
lemma thr_value (hI : I.Valid) (hS : I.Standing) (M : (Fin n → Fin m) → ℝ)
    (hMn : ∀ ω, 0 ≤ M ω) (β : ℝ) (hβ1 : β < 1) (Q : ℝ) (hQ : 0 < Q) (seeds : Fin n → E.Seed)
    (hest : ∀ e t ω ω', I.Agree t ω ω' → E.est e t ω = E.est e t ω') [DecidablePred fun ω =>
      ∀ k : Fin n, acc E (I.doob M) β (seeds k) k.val ω] :
    Q * (1 - β) * ∑ ω, I.prob ω * M ω *
        (if Q ≤ I.ratioMax (I.doob M) ω ∧ ∀ k : Fin n, acc E (I.doob M) β (seeds k) k.val ω
          then 1 else 0) ≤
      ∑ ω, I.prob ω * I.payoff (I.thresholdStop E Q seeds ω) ω := by
  classical
  let G : Fin n → (Fin n → Fin m) → ℝ := fun k ω =>
    if I.thresholdStop E Q seeds ω = k.val ∧ acc E (I.doob M) β (seeds k) k.val ω then 1 else 0
  have hZm : ∀ t, ∀ ω ω', I.Agree t ω ω' → I.doob M t ω = I.doob M t ω' :=
    fun t ω ω' h => I.l2_condExp_measurable M t ω ω' h
  have hGm : ∀ k : Fin n, ∀ ω ω', I.Agree (k.val + 1) ω ω' → G k ω = G k ω' := by
    intro k ω ω' h
    have hc : ∀ i ≤ k.val, cond I E Q seeds ω i ↔ cond I E Q seeds ω' i := by
      intro i hi
      unfold cond
      refine exists_congr fun hin => ?_
      have h' := I.l2_agree_mono (show i + 1 ≤ k.val + 1 by omega) h
      rw [hest _ _ ω ω' h', I.c4_X_congr h' ⟨i, hin⟩ (Nat.lt_succ_self _)]
    have h1 : I.thresholdStop E Q seeds ω = k.val ↔ I.thresholdStop E Q seeds ω' = k.val := by
      rw [thr_eq_iff I E Q seeds ω _ k.2, thr_eq_iff I E Q seeds ω' _ k.2]
      refine and_congr (hc _ le_rfl) (forall₂_congr fun i hi => not_congr (hc i hi.le))
    have h2 : acc E (I.doob M) β (seeds k) k.val ω ↔ acc E (I.doob M) β (seeds k) k.val ω' := by
      unfold acc
      rw [hZm _ ω ω' h, hest _ _ ω ω' h]
    simp only [G, h1, h2]
  have key : ∀ k : Fin n, Q * (1 - β) * ∑ ω, I.prob ω * G k ω * M ω ≤
      ∑ ω, I.prob ω * G k ω * I.X k ω := by
    intro k
    rw [← sum_condExp I hI M (G k) (k.val + 1) (hGm k), Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : I.thresholdStop E Q seeds ω = k.val ∧ acc E (I.doob M) β (seeds k) k.val ω
    · have hG : G k ω = 1 := if_pos h
      rw [hG, mul_one]
      have hc := ((thr_eq_iff I E Q seeds ω _ k.2).1 h.1).1
      obtain ⟨_, hc⟩ := hc
      have h3 : Q * ((1 - β) * I.doob M (k.val+1) ω) ≤ I.X k ω :=
        le_trans (mul_le_mul_of_nonneg_left h.2.1 hQ.le) hc
      have h4 := mul_le_mul_of_nonneg_left h3 (I.l2_prob_nonneg hI ω)
      unfold Instance.doob at h4
      linarith
    · have hG : G k ω = 0 := if_neg h
      rw [hG]; simp
  have h1 : ∑ ω, I.prob ω * M ω *
        (if Q ≤ I.ratioMax (I.doob M) ω ∧ ∀ k : Fin n, acc E (I.doob M) β (seeds k) k.val ω
          then 1 else 0) ≤ ∑ k : Fin n, ∑ ω, I.prob ω * G k ω * M ω := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hpM : 0 ≤ I.prob ω * M ω := mul_nonneg (I.l2_prob_nonneg hI ω) (hMn ω)
    have e : ∑ k : Fin n, I.prob ω * G k ω * M ω = I.prob ω * M ω * ∑ k, G k ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hpM
    have hG0 : ∀ k, 0 ≤ G k ω := fun k => by simp only [G]; split <;> norm_num
    split
    · rename_i h
      obtain ⟨hρ, hall⟩ := h
      unfold Instance.ratioMax at hρ
      rw [Finset.le_fold_max] at hρ
      rcases hρ with hρ | ⟨s, _, hs⟩
      · linarith
      have hZpos : 0 < I.doob M (s.val + 1) ω := by
        have hnn : 0 ≤ I.doob M (s.val + 1) ω := by
          unfold Instance.doob Instance.condExp
          refine div_nonneg (Finset.sum_nonneg fun x _ =>
            mul_nonneg (I.l2_prob_nonneg hI x) (hMn x)) ?_
          unfold Instance.cylProb
          exact Finset.sum_nonneg fun x _ => I.l2_prob_nonneg hI x
        rcases hnn.eq_or_lt with h | h
        · rw [← h, div_zero] at hs; linarith
        · exact h
      have hcs : cond I E Q seeds ω s.val := by
        refine ⟨s.2, ?_⟩
        rw [le_div_iff₀ hZpos] at hs
        exact le_trans (mul_le_mul_of_nonneg_left (hall s).2 hQ.le) hs
      have hlt := thr_lt_of I E Q seeds ω _ hcs
      have h5 : G ⟨_, hlt⟩ ω = 1 := if_pos ⟨rfl, hall ⟨_, hlt⟩⟩
      rw [← h5]
      exact Finset.single_le_sum (f := fun k => G k ω) (fun k _ => hG0 k) (Finset.mem_univ _)
    · exact Finset.sum_nonneg fun k _ => hG0 k
  have h2 : ∑ k : Fin n, ∑ ω, I.prob ω * G k ω * I.X k ω ≤
      ∑ ω, I.prob ω * I.payoff (I.thresholdStop E Q seeds ω) ω := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    have e : ∑ k : Fin n, I.prob ω * G k ω * I.X k ω = I.prob ω * ∑ k, G k ω * I.X k ω := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (I.l2_prob_nonneg hI ω)
    by_cases hlt : I.thresholdStop E Q seeds ω < n
    · rw [Finset.sum_eq_single (⟨_, hlt⟩ : Fin n)]
      · unfold Instance.payoff
        rw [dif_pos hlt]
        have : G ⟨_, hlt⟩ ω ≤ 1 := by simp only [G]; split <;> norm_num
        exact (mul_le_mul_of_nonneg_right this (I.l2_X_nonneg hI _ _)).trans (one_mul _).le
      · intro k _ hk
        have : G k ω = 0 := by
          refine if_neg fun h => hk (Fin.ext h.1.symm)
        rw [this, zero_mul]
      · simp
    · have : ∀ k : Fin n, G k ω * I.X k ω = 0 := by
        intro k
        have : G k ω = 0 := by
          refine if_neg fun h : I.thresholdStop E Q seeds ω = k.val ∧
            acc E (I.doob M) β (seeds k) k.val ω => hlt (h.1 ▸ k.2)
        rw [this, zero_mul]
      rw [Finset.sum_eq_zero fun k _ => this k]
      exact payoff_nonneg I hI _ _
  calc _ ≤ Q * (1 - β) * ∑ k : Fin n, ∑ ω, I.prob ω * G k ω * M ω :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hQ.le (by linarith))
    _ = ∑ k : Fin n, Q * (1 - β) * ∑ ω, I.prob ω * G k ω * M ω := Finset.mul_sum _ _ _
    _ ≤ ∑ k : Fin n, ∑ ω, I.prob ω * G k ω * I.X k ω := Finset.sum_le_sum fun k _ => key k
    _ ≤ _ := h2

end BayesOptStop.Scheme.Dev.L5

namespace BayesOptStop.Scheme

open BayesOptStop.Scheme.Dev.L5 in
theorem chk_lemma_5 {K m n : ℕ} (I : Instance K m n) (hI : I.Valid) (hS : I.Standing)
    (β α : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (A : Policy m n) (hA : I.PolicyValid A) (hcomp : I.Competitive A α I.pathMax)
    (E : ℕ → Estimator m n) (hE : ∀ ℓ, I.EstimatorGuarantee (E ℓ) (I.Zseq α ℓ) β) (j : ℕ) :
    alphaSeq α j * (1 - β) ^ 2 * I.expect (I.Mseq α j) ≤ I.reward (I.alg2 A α E j) ∧
      alphaSeq α j * (1 - β) ^ 2 * I.ON ≤ alphaSeq α j * (1 - β) ^ 2 * I.expect (I.Mseq α j) := by
  classical
  have haq := fun q => Instance.c4_alpha α hα0 hα1 q
  refine ⟨?_, mul_le_mul_of_nonneg_left (ON_le I hI _ (I.c4_cert hI hS α j)
    (expect_M_nonneg I hI α hα0 hα1 j)) (mul_nonneg (haq j).1.le (sq_nonneg _))⟩
  induction j with
  | zero =>
    have h1 : α * I.expect I.pathMax ≤ I.reward A := by
      have := hcomp
      unfold Instance.Competitive at this
      rwa [expect_doob I hI] at this
    have h2 : (1 - β) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h3 := expect_M_nonneg I hI α hα0 hα1 0
    show α * (1 - β) ^ 2 * I.expect I.pathMax ≤ I.reward A
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_right ?_ h3
    exact (mul_le_mul_of_nonneg_left h2 hα0.le).trans (mul_one _).le
  | succ j ih =>
    set B := I.alg2 A α E j with hB
    set a := alphaSeq α j with ha
    set F := E j with hF
    set M := I.Mseq α j with hM
    have ha0 : 0 < a := (haq j).1
    have ha1 : a ≤ 1 := (haq j).2
    have hMn : ∀ ω, 0 ≤ M ω := M_nonneg I hI α hα0 hα1 j
    obtain ⟨hFm, hFh, hFg⟩ := hE j
    have hBm : ∀ ω, Measurable fun u => B.stop u ω :=
      alg2_measurable I A hA.1 α E (fun ℓ _ => (hE ℓ).1)
    set γ := 1 / (1 + Real.log (1 / a)) with hγ
    have hlog : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
    have hγ0 : 0 < γ := by positivity
    have hγ1 : γ ≤ 1 := by rw [hγ, div_le_one (by positivity)]; linarith
    have hnext : alphaSeq α (j + 1) = γ := rfl
    -- the two branches
    let f : B.Seed → ℝ := fun u => ∑ ω, I.prob ω * I.payoff (B.stop u ω) ω
    let g : ℝ × (Fin n → F.Seed) → ℝ := fun p =>
      ∑ ω, I.prob ω * I.payoff (I.thresholdStop F (a ^ p.1) p.2 ω) ω
    have hpm : Measurable fun v : ℝ => a ^ v := by fun_prop
    have hτm : ∀ ω, Measurable fun p : ℝ × (Fin n → F.Seed) =>
        I.thresholdStop F (a ^ p.1) p.2 ω := fun ω =>
      (thr_measurable I F hFm ω).comp
        (Measurable.prodMk (hpm.comp measurable_fst) measurable_snd)
    set π := (Measure.pi fun _ : Fin n => F.law) with hπ
    have hgint : Integrable g (unif01.prod π) :=
      sum_payoff_integrable (Ω := ℝ × (Fin n → F.Seed)) I hI (unif01.prod π)
        (fun p ω => I.thresholdStop F (a ^ p.1) p.2 ω) hτm
    set T := ∫ p, g p ∂(unif01.prod π) with hT
    have hsplit : I.reward (I.alg2 A α E (j + 1)) = γ * I.reward B + (1 - γ) * T := by
      have hm : ∀ ω, Measurable fun u => (I.alg2 A α E (j+1)).stop u ω :=
        alg2_measurable I A hA.1 α E (fun ℓ _ => (hE ℓ).1)
      have hint := sum_payoff_integrable I hI (I.alg2 A α E (j+1)).law
        (I.alg2 A α E (j+1)).stop hm
      change Integrable (fun u : ℝ × ℝ × (Fin n → F.Seed) × B.Seed =>
        ∑ ω, I.prob ω * I.payoff (if u.1 < γ then B.stop u.2.2.2 ω
          else I.thresholdStop F (a ^ u.2.1) u.2.2.1 ω) ω)
        (unif01.prod (unif01.prod (π.prod B.law))) at hint
      change ∫ u : ℝ × ℝ × (Fin n → F.Seed) × B.Seed,
        ∑ ω, I.prob ω * I.payoff (if u.1 < γ then B.stop u.2.2.2 ω
          else I.thresholdStop F (a ^ u.2.1) u.2.2.1 ω) ω
        ∂(unif01.prod (unif01.prod (π.prod B.law))) = _
      rw [integral_prod _ hint]
      have inner : ∀ x : ℝ, (∫ y : ℝ × (Fin n → F.Seed) × B.Seed,
          ∑ ω, I.prob ω * I.payoff (if x < γ then B.stop y.2.2 ω
            else I.thresholdStop F (a ^ y.1) y.2.1 ω) ω ∂(unif01.prod (π.prod B.law)))
          = if x < γ then I.reward B else T := by
        intro x
        split
        · have : (∫ y : ℝ × (Fin n → F.Seed) × B.Seed, f y.2.2 ∂(unif01.prod (π.prod B.law)))
              = ∫ u, f u ∂B.law := by
            rw [integral_fun_snd (fun z : (Fin n → F.Seed) × B.Seed => f z.2), probReal_univ,
              one_smul, integral_fun_snd f, probReal_univ, one_smul]
          exact this
        · have hmp : MeasurePreserving (Prod.map id Prod.fst :
              ℝ × (Fin n → F.Seed) × B.Seed → ℝ × (Fin n → F.Seed))
              (unif01.prod (π.prod B.law)) (unif01.prod π) :=
            (MeasurePreserving.id unif01).prod measurePreserving_fst
          have : (∫ y : ℝ × (Fin n → F.Seed) × B.Seed, g (Prod.map id Prod.fst y)
              ∂(unif01.prod (π.prod B.law))) = T := by
            rw [hT, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
            rw [hmp.map_eq]; exact hgint.aestronglyMeasurable
          exact this
      rw [integral_congr_ae (Filter.Eventually.of_forall inner), unif_ite γ _ _ hγ0.le hγ1]
    -- the induction hypothesis
    have hih : a * (1 - β) ^ 2 * I.expect M ≤ I.reward B := ih
    have hρ : ∀ ω, 0 < I.prob ω → I.ratioMax (I.doob M) ω ≤ 1 :=
      fun ω hω => I.c4_rho_le_one hI hS α j ω hω
    have hEnext : I.expect (I.Mseq α (j + 1)) = a * I.expect M +
        ∑ ω, I.prob ω * M ω * max (I.ratioMax (I.doob M) ω - a) 0 := by
      unfold Instance.expect
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have : I.Mseq α (j+1) ω = M ω * max (I.ratioMax (I.doob M) ω) a := rfl
      rw [this]
      have : max (I.ratioMax (I.doob M) ω) a = a + max (I.ratioMax (I.doob M) ω - a) 0 := by
        rw [← max_add_add_left]; congr 1 <;> ring
      rw [this]; ring
    set S := ∑ ω, I.prob ω * M ω * max (I.ratioMax (I.doob M) ω - a) 0 with hSdef
    have hthr : (1 - γ) * T ≥ γ * (1 - β) ^ 2 * S := by
      have hγL : 1 - γ = γ * Real.log (1 / a) := by
        rw [hγ]; field_simp; ring
      rcases ha1.eq_or_lt with h1 | h1
      · have hS0 : S = 0 := by
          refine Finset.sum_eq_zero fun ω _ => ?_
          rcases (I.l2_prob_nonneg hI ω).eq_or_lt with h | h
          · rw [← h]; ring
          · have := hρ ω h
            rw [max_eq_right (by rw [h1]; linarith), mul_zero]
        have : γ = 1 := by rw [hγ, h1]; simp
        rw [hS0, this]; simp
      · have hL : 0 < Real.log (1 / a) := Real.log_pos (by rw [lt_div_iff₀ ha0]; linarith)
        have main : (1 - β) ^ 2 * (S / Real.log (1 / a)) ≤ T := by
          let h : ℝ → ℝ := fun v => (1 - β) ^ 2 * ∑ ω, I.prob ω * M ω *
            (if a ^ v ≤ I.ratioMax (I.doob M) ω then a ^ v else 0)
          have hhm : ∀ ω, Integrable (fun v : ℝ =>
              if a ^ v ≤ I.ratioMax (I.doob M) ω then a ^ v else 0) unif01 := by
            intro ω
            refine Integrable.of_bound (Measurable.aestronglyMeasurable
              (Measurable.ite (measurableSet_le hpm measurable_const) hpm measurable_const)) 1 ?_
            unfold unif01
            refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun v hv => ?_)
            have h0 : 0 ≤ a ^ v := (Real.rpow_pos_of_pos ha0 v).le
            have h2 : a ^ v ≤ 1 := Real.rpow_le_one ha0.le ha1 hv.1.le
            split
            · rw [Real.norm_of_nonneg h0]; exact h2
            · simp
          have hhint : Integrable h unif01 :=
            (integrable_finsetSum _ fun ω _ => (hhm ω).const_mul _).const_mul _
          have hhval : ∫ v, h v ∂unif01 = (1 - β) ^ 2 * (S / Real.log (1 / a)) := by
            simp only [h]
            rw [integral_const_mul, integral_finsetSum _ fun ω _ => (hhm ω).const_mul _]
            congr 1
            rw [hSdef, Finset.sum_div]
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [integral_const_mul]
            rcases (I.l2_prob_nonneg hI ω).eq_or_lt with h0 | h0
            · rw [← h0]; simp
            · rw [unif_rpow a _ ha0 h1 (hρ ω h0)]; ring
          have hpt : ∀ v, h v ≤ ∫ s, g (v, s) ∂π := by
            intro v
            set Q := a ^ v with hQ
            have hQ0 : 0 < Q := Real.rpow_pos_of_pos ha0 v
            let good : (Fin n → Fin m) → Set (Fin n → F.Seed) := fun ω =>
              {s | ∀ k : Fin n, acc F (I.doob M) β (s k) k.val ω}
            have hgood : ∀ ω, 0 < I.prob ω → MeasurableSet (good ω) ∧ 1 - β ≤ π.real (good ω) :=
              fun ω hω => est_all I F hI (I.doob M) β hβ0 hFm hFg ω hω
            have hgm : ∀ ω, MeasurableSet (good ω) := by
              intro ω
              have : good ω = ⋂ k : Fin n, (fun s => s k) ⁻¹'
                  {e | acc F (I.doob M) β e k.val ω} := by
                ext s; simp [good]
              rw [this]
              exact MeasurableSet.iInter fun k => (measurable_pi_apply k)
                ((measurableSet_le measurable_const (hFm _ _)).inter
                  (measurableSet_le (hFm _ _) measurable_const))
            let low : (Fin n → F.Seed) → ℝ := fun s => Q * (1 - β) * ∑ ω,
              (I.prob ω * M ω * (if Q ≤ I.ratioMax (I.doob M) ω then 1 else 0)) *
                (good ω).indicator (fun _ => (1:ℝ)) s
            have hlow : ∀ s, low s ≤ g (v, s) := by
              intro s
              have := thr_value I F hI hS M hMn β hβ1 Q hQ0 s hFh
              refine le_trans (le_of_eq ?_) this
              simp only [low]
              congr 1
              refine Finset.sum_congr rfl fun ω _ => ?_
              by_cases h2 : Q ≤ I.ratioMax (I.doob M) ω
              · by_cases h3 : s ∈ good ω
                · have h4 : ∀ k : Fin n, acc F (I.doob M) β (s k) k.val ω := h3
                  rw [Set.indicator_of_mem h3, if_pos h2, if_pos ⟨h2, h4⟩]; ring
                · have h4 : ¬ (Q ≤ I.ratioMax (I.doob M) ω ∧ ∀ k : Fin n, acc F (I.doob M) β (s k) k.val ω) :=
                    fun c => h3 c.2
                  rw [Set.indicator_of_notMem h3, if_neg h4]; ring
              · have h4 : ¬ (Q ≤ I.ratioMax (I.doob M) ω ∧ ∀ k : Fin n, acc F (I.doob M) β (s k) k.val ω) :=
                  fun c => h2 c.1
                rw [if_neg h2, if_neg h4]; ring
            have hindint : ∀ ω, Integrable (fun s => (good ω).indicator (fun _ => (1:ℝ)) s) π :=
              fun ω => (integrable_const _).indicator (hgm ω)
            have hlowint : Integrable low π :=
              (integrable_finsetSum _ fun ω _ => (hindint ω).const_mul _).const_mul _
            have hgvint : Integrable (fun s => g (v, s)) π :=
              sum_payoff_integrable I hI _ (fun s ω => I.thresholdStop F (a ^ v) s ω)
                (fun ω => (hτm ω).comp measurable_prodMk_left)
            refine le_trans ?_ (integral_mono hlowint hgvint hlow)
            simp only [low, h]
            rw [integral_const_mul, integral_finsetSum _ fun ω _ => (hindint ω).const_mul _,
              Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [integral_const_mul, integral_indicator_const _ (hgm ω), smul_eq_mul, mul_one,
              ← hQ]
            rcases (I.l2_prob_nonneg hI ω).eq_or_lt with h0 | h0
            · rw [← h0]; simp
            by_cases h2 : Q ≤ I.ratioMax (I.doob M) ω
            · rw [if_pos h2, if_pos h2, mul_one]
              have h5 := (hgood ω h0).2
              have h6 : 0 ≤ Q * (1 - β) * (I.prob ω * M ω) :=
                mul_nonneg (mul_nonneg hQ0.le (by linarith)) (mul_nonneg h0.le (hMn ω))
              have h7 := mul_le_mul_of_nonneg_left h5 h6
              linear_combination h7
            · rw [if_neg h2, if_neg h2]; simp
          rw [← hhval, hT, integral_prod _ hgint]
          exact integral_mono hhint hgint.integral_prod_left hpt
        rw [hγL]
        have h8 := mul_le_mul_of_nonneg_left main (mul_nonneg hγ0.le hL.le)
        have e : γ * Real.log (1 / a) * ((1 - β) ^ 2 * (S / Real.log (1 / a))) =
            γ * (1 - β) ^ 2 * S := by
          field_simp
        rw [e] at h8
        exact h8
    rw [hnext, hsplit, hEnext]
    have h9 := mul_le_mul_of_nonneg_left hih hγ0.le
    nlinarith

end BayesOptStop.Scheme
end

theorem solution : type_of% @BayesOptStop.Scheme.chk_lemma_5 := @BayesOptStop.Scheme.chk_lemma_5
