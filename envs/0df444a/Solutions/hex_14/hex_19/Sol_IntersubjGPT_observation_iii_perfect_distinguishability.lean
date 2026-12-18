-- Prove2me | solution 1 for IntersubjGPT.observation_iii_perfect_distinguishability
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T23:41:52.222081+00:00
-- url     : https://prove2.me/submissions/7558d63f-fe7d-49c4-b9d1-e52775843801

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

open IntersubjGPT

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace O3

universe w v

/-- `ℝ` (lifted to universe `w`) with the indiscrete topology. -/
def IR : Type w := ULift.{w} ℝ

instance : AddCommGroup IR := inferInstanceAs (AddCommGroup (ULift ℝ))
noncomputable instance : Module ℝ IR := inferInstanceAs (Module ℝ (ULift ℝ))
instance : TopologicalSpace IR := ⊤
instance : IsTopologicalAddGroup IR where
  continuous_add := continuous_top
  continuous_neg := continuous_top
instance : ContinuousSMul ℝ IR where
  continuous_smul := continuous_top

/-- The real coordinate. -/
def r (x : IR.{w}) : ℝ := ULift.down x

lemma r_add (x y : IR.{w}) : r (x + y) = r x + r y := rfl
lemma r_smul (c : ℝ) (x : IR.{w}) : r (c • x) = c * r x := rfl
lemma r_inj {x y : IR.{w}} (h : r x = r y) : x = y := ULift.ext _ _ h

/-- The state space: the open segment `(0, 1)`. -/
def S : Set IR.{w} := {x | 0 < r x ∧ r x < 1}

lemma compact_all (T : Set IR.{w}) : IsCompact T := by
  intro f hf hfT
  have hne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Filter.principal_empty, le_bot_iff] at hfT
    exact hf.ne hfT
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, ?_⟩
  rw [ClusterPt]
  have : nhds x = (⊤ : Filter IR.{w}) := by
    show @nhds IR ⊤ x = ⊤
    exact nhds_top
  rw [this, top_inf_eq]
  exact hf

lemma S_convex : Convex ℝ (S : Set IR.{w}) := by
  intro x hx y hy a b ha hb hab
  simp only [S, Set.mem_ofPred_eq, r_add, r_smul] at hx hy ⊢
  rcases (eq_or_lt_of_le ha) with h | h
  · subst h
    have hb1 : b = 1 := by linarith
    subst hb1
    constructor <;> linarith
  · have h1 : a * r x < a := by nlinarith
    have h2 : b * r y ≤ b := by nlinarith
    have h3 : 0 < a * r x := mul_pos h hx.1
    have h4 : 0 ≤ b * r y := mul_nonneg hb hy.1.le
    constructor <;> linarith

/-- The effect `s ↦ r s` on `S`. -/
def e0 : ↥(S.{w}) → ℝ := fun s => r (s : IR)

lemma e0_eff : e0 ∈ effects (S.{w}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t q θ _ _ h
    simp only [e0]
    rw [h, r_add, r_smul, r_smul]
  · intro s; exact le_of_lt s.2.1
  · intro s; exact le_of_lt s.2.2

noncomputable def Sys : GPTSystem IR.{w} where
  S := S
  isCompact := compact_all _
  convex := S_convex
  separated := by
    intro s₁ s₂ h
    refine ⟨e0, e0_eff, ?_⟩
    intro he
    apply h
    exact Subtype.ext (r_inj he)

/-- An effect below both `s` and `1 - s` vanishes. -/
lemma nonpos_of_le (f : ↥(S.{w}) → ℝ) (hf : f ∈ effects S.{w})
    (hle : ∀ s, f s ≤ r (s : IR) ∧ f s ≤ 1 - r (s : IR)) : ∀ s, f s ≤ 0 := by
  intro q
  by_contra hpos
  push Not at hpos
  have hq : 0 < r (q : IR) ∧ r (q : IR) < 1 := q.2
  have hδ1 : f q < 1 := by have := (hle q).1; linarith [hq.2]
  have ha : (ULift.up (r (q : IR) * f q) : IR.{w}) ∈ S.{w} := by
    show 0 < r (q : IR) * f q ∧ r (q : IR) * f q < 1
    constructor
    · exact mul_pos hq.1 hpos
    · nlinarith
  have hb : (ULift.up (1 - (1 - r (q : IR)) * f q) : IR.{w}) ∈ S.{w} := by
    show 0 < 1 - (1 - r (q : IR)) * f q ∧ 1 - (1 - r (q : IR)) * f q < 1
    constructor
    · nlinarith
    · have : 0 < (1 - r (q : IR)) * f q := mul_pos (by linarith) hpos
      linarith
  have haff := hf.1 ⟨_, ha⟩ ⟨_, hb⟩ q (1 - r (q : IR)) (by linarith) (by linarith) (by
    apply r_inj
    rw [r_add, r_smul, r_smul]
    show r (q : IR) = (1 - r (q : IR)) * (r (q : IR) * f q) +
      (1 - (1 - r (q : IR))) * (1 - (1 - r (q : IR)) * f q)
    ring)
  have h1 := (hle ⟨_, ha⟩).1
  have h2 := (hle ⟨_, hb⟩).2
  change f ⟨_, ha⟩ ≤ r (q : IR) * f q at h1
  change f ⟨_, hb⟩ ≤ 1 - (1 - (1 - r (q : IR)) * f q) at h2
  have hx : r (q : IR) * (1 - r (q : IR)) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * r (q : IR) - 1)]
  have e1 : (1 - r (q : IR)) * f ⟨_, ha⟩ ≤ (1 - r (q : IR)) * (r (q : IR) * f q) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have e2 : (1 - (1 - r (q : IR))) * f ⟨_, hb⟩ ≤
      (1 - (1 - r (q : IR))) * (1 - (1 - (1 - r (q : IR)) * f q)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have : f q ≤ 2 * (r (q : IR) * (1 - r (q : IR))) * f q := by
    rw [haff]; nlinarith
  nlinarith

/-- The two effects `s` and `1 - s`. -/
def eff (b : Bool) : ↥(S.{w}) → ℝ := fun s => if b then r (s : IR) else 1 - r (s : IR)

lemma eff_mem (b : Bool) : eff.{w} b ∈ effects S.{w} := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t q θ _ _ h
    have hq : r (q : IR) = θ * r (s : IR) + (1 - θ) * r (t : IR) := by
      rw [h, r_add, r_smul, r_smul]
    cases b <;> simp only [eff, Bool.false_eq_true, if_false, if_true] <;> rw [hq] <;> ring
  · intro s; have := s.2; cases b <;> simp [eff] <;> linarith [this.1, this.2]
  · intro s; have := s.2; cases b <;> simp [eff] <;> linarith [this.1, this.2]

/-- The measurement `A = (s, 1 - s)`. -/
def Am : ULift.{v} Bool → ↥(S.{w}) → ℝ := fun x => eff x.down

lemma sum_ulift_bool {α : Type*} [AddCommMonoid α] (g : ULift.{v} Bool → α) :
    ∑ x, g x = g ⟨true⟩ + g ⟨false⟩ := by
  rw [← Equiv.sum_comp Equiv.ulift.symm, Fintype.sum_bool]
  rfl

lemma Am_meas : (Am : ULift.{v} Bool → ↥(S.{w}) → ℝ) ∈ Meas (effects S.{w}) 1 (ULift.{v} Bool) := by
  refine ⟨fun x => eff_mem _, ?_⟩
  rw [sum_ulift_bool]
  funext s
  simp [Am, eff]

lemma Am_cis : IsCompletelyIntersubjective (effects S.{w}) 1 (Am : ULift.{v} Bool → ↥(S.{w}) → ℝ) := by
  intro Y _ _ B hB hcg C hC
  obtain ⟨π, hπ⟩ := hcg
  obtain ⟨⟨hCeff, hCsum⟩, hrow, hcol⟩ := hC
  have hBy : ∀ y s, B y s = (if π ⟨true⟩ = y then r (s : IR) else 0) +
      (if π ⟨false⟩ = y then 1 - r (s : IR) else 0) := by
    intro y s
    rw [← hπ y, Finset.sum_apply, Finset.sum_filter, sum_ulift_bool]
    simp only [Am, eff, if_true, Bool.false_eq_true, if_false]
  have hCnn : ∀ p s, 0 ≤ C p s := fun p s => (hCeff p).2.1 s
  have hoff : ∀ y y', y ≠ y' → ∀ s, C (y, y') s = 0 := by
    intro y y' hyy'
    have hle1 : ∀ s, C (y, y') s ≤ B y s := by
      intro s
      rw [← hrow y, Finset.sum_apply]
      exact Finset.single_le_sum (f := fun y'' => C (y, y'') s) (fun i _ => hCnn _ s)
        (Finset.mem_univ y')
    have hle2 : ∀ s, C (y, y') s ≤ B y' s := by
      intro s
      rw [← hcol y', Finset.sum_apply]
      exact Finset.single_le_sum (f := fun y'' => C (y'', y') s) (fun i _ => hCnn _ s)
        (Finset.mem_univ y)
    have hmin : ∀ s, C (y, y') s ≤ r (s : IR) ∧ C (y, y') s ≤ 1 - r (s : IR) := by
      intro s
      have h1 := hle1 s
      have h2 := hle2 s
      rw [hBy] at h1 h2
      have hs : 0 < r (s : IR) ∧ r (s : IR) < 1 := s.2
      by_cases hT : π ⟨true⟩ = y <;> by_cases hF : π ⟨false⟩ = y
      · have hT' : π ⟨true⟩ ≠ y' := fun h => hyy' (hT.symm.trans h)
        have hF' : π ⟨false⟩ ≠ y' := fun h => hyy' (hF.symm.trans h)
        rw [if_neg hT', if_neg hF'] at h2
        constructor <;> linarith
      · have hT' : π ⟨true⟩ ≠ y' := fun h => hyy' (hT.symm.trans h)
        rw [if_pos hT, if_neg hF] at h1
        rw [if_neg hT'] at h2
        constructor
        · linarith
        · split_ifs at h2 <;> linarith
      · have hF' : π ⟨false⟩ ≠ y' := fun h => hyy' (hF.symm.trans h)
        rw [if_neg hT, if_pos hF] at h1
        rw [if_neg hF'] at h2
        constructor
        · split_ifs at h2 <;> linarith
        · linarith
      · rw [if_neg hT, if_neg hF] at h1
        constructor <;> linarith
    intro s
    exact le_antisymm (nonpos_of_le _ (hCeff (y, y')) hmin s) (hCnn _ s)
  intro s
  simp only [Pi.smul_apply, smul_eq_mul, one_mul, Pi.one_apply, Finset.sum_apply]
  have htot : ∑ p : Y × Y, C p s = 1 := by
    rw [← Finset.sum_apply, hCsum]; rfl
  rw [Fintype.sum_prod_type] at htot
  have hin : ∀ y, ∑ y', C (y, y') s = C (y, y) s := by
    intro y
    rw [Finset.sum_eq_single y]
    · intro y' _ hy'; exact hoff y y' (Ne.symm hy') s
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hin] at htot
  rw [htot]

lemma Am_ne (x : ULift.{v} Bool) : (Am : ULift.{v} Bool → ↥(S.{w}) → ℝ) x ≠ 0 := by
  intro h0
  have hm : (ULift.up (1 / 2 : ℝ) : IR.{w}) ∈ S.{w} := by
    show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    constructor <;> norm_num
  have := congrFun h0 ⟨_, hm⟩
  rcases x with ⟨b⟩
  cases b <;> simp [Am, eff, r] at this <;> norm_num at this

lemma Am_lt (s : ↥(S.{w})) : (Am : ULift.{v} Bool → ↥(S.{w}) → ℝ) ⟨true⟩ s < 1 := by
  simp only [Am, eff, if_true]
  exact s.2.2

end O3

/-- **Disproof.** In `E = ℝ` with the indiscrete topology (a topological vector space in which every
set is compact), the open segment `S = (0, 1)` is a GPT state space. The measurement
`A = (s, 1 - s)` is completely intersubjective with no zero outcome, but `s < 1` on `S`, so no state
is perfectly distinguished by its first outcome. -/
theorem solution : ¬ (∀ {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type} [Fintype X] (A : X → Sys.S → ℝ) (hA : A ∈ Meas (effects Sys.S) 1 X)
    (hCIS : IsCompletelyIntersubjective (effects Sys.S) 1 A) (hne : ∀ x, A x ≠ 0),
    ∃ s : X → Sys.S, PerfectlyDistinguishes A s) := by
  intro h
  obtain ⟨s, hs⟩ := h (E := O3.IR) O3.Sys (X := ULift Bool) O3.Am O3.Am_meas O3.Am_cis O3.Am_ne
  have h1 := hs ⟨true⟩
  have h2 := O3.Am_lt (s ⟨true⟩)
  linarith
