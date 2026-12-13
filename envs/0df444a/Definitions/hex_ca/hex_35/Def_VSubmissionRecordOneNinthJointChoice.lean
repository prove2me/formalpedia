-- Prove2me | Definitions.hex_ca.hex_35.Def_VSubmissionRecordOneNinthJointChoice
-- name    : VSubmissionRecordOneNinthJointChoice
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:10:24.740244+00:00
-- url     : https://prove2.me/theorems/ca355585-844f-54aa-9c8e-03ba693a3ac6
-- title:
--   Van der Waerden module Submission.Record.OneNinthJointChoice
-- statement:
--   Module `Submission.Record.OneNinthJointChoice` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_76.hex_af.Def_VSubmissionRecordOneNinthGlobalLowLight
import Definitions.hex_d0.hex_fc.Def_VSubmissionRecordNoRepeatAsymptotics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

set_option linter.unusedSectionVars false
variable [cfg : FixedCoeff]

open Filter Topology
open FiniteProbability

/-- The assignment space is the finite image of the literal perturbation
key on the entire cyclic group. -/
abbrev OneNinthAmbientAssignment {k : ℕ} (s : OneNinthPrimeScale k) :=
  GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
    perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x) → Bool

theorem oneNinthSourceUniformCount_pos {k : ℕ} (s : OneNinthPrimeScale k) :
    0 < oneNinthSourceUniformCount s :=
  Nat.mul_pos (pow_pos (lt_of_lt_of_le (by decide : 0 < 3) s.k_lower) 2)
    (dilation_pos _ _)

/-- The short-word condition used by the existing joint sampler, separated
from the choice of outer coloring. -/
def OneNinthShortAvoids {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s) : Prop :=
  ∀ w ∈ o.words, IsEligibleActualShortWord s.mesh
    (n := oneNinthSourceUniformCount s) (M := k / 2) (Ms := fixedScale k)
    (D := s.D) (k := k) (h₀ := 2 * k) (hn := oneNinthSourceUniformCount_pos s)
    (1 / 2 : ℝ) w → o.color ∉ shortBad w (fixedScale k) (1 / 3355443200 : ℝ)

/-- The existing affine and no-repeat families all use the same assignment. -/
structure OneNinthJointAvoids {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (ξ : OneNinthAmbientAssignment s) : Prop where
  low : ξ ∉ runCodePositionFlipPeriodFamily (H := 2 * k)
    (M := fixedScale k) (oneNinthGlobalRunCodeKeyWords k s) false
  high : ∀ w, w ∈ o.words → IsEligibleActualShortWord s.mesh
    (n := oneNinthSourceUniformCount s) (M := k / 2) (Ms := fixedScale k)
    (D := s.D) (k := k) (h₀ := 2 * k) (hn := oneNinthSourceUniformCount_pos s)
    (1 / 2 : ℝ) w → ∀ key ∈ oneNinthGlobalRunCodeKeyWords k s, ∀ target : Bool, ∃ j,
      Bool.xor (o.color (w j)) (ξ (key j)) ≠ target
  affineRich : ∀ w, w ∈ o.words →
    (∀ b : Bool, k ≤ 100 * (Finset.univ.filter fun j : Fin k => o.color (w j) = b).card) →
    ∀ key ∈ oneNinthGlobalRunCodeKeyWords k s, ∀ target : Bool,
      ξ ∉ SparsePerturbation.targetEvent (fun j => (o.color (w j), key j)) target
  noRepeat : ∀ b : Bool,
    ξ ∉ ((oneNinthNoRepeatRichSignatures s o (oneNinthSourceUniformCount_pos s)
      (fcG) b).biUnion fun σ => SparsePerturbation.targetEvent σ b)

/-- Reserve a quarter of the Bernoulli mass for an additional bad-event
family. Avoid it with the same assignment as the existing families, for
any outer coloring satisfying the short-word condition. -/
theorem eventually_oneNinth_joint_ambient_choice_with_extra :
    ∀ᶠ k : ℕ in atTop, ∀ (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s),
      OneNinthShortAvoids s o → ∀ extraEvents : Finset (OneNinthAmbientAssignment s),
      prob (bernoulliWeight (2 * (k : ℝ) ^ (-fcB : ℝ))) extraEvents ≤ 1 / 4 →
      ∃ ξ : OneNinthAmbientAssignment s, OneNinthJointAvoids s o ξ ∧ ξ ∉ extraEvents := by
  have hbudget := eventually_oneNinth_actual_low_high_budget
  have hnoRepeatProb := eventually_oneNinth_noRepeat_rich_union_probability_lt_one
  have hlow := eventually_oneNinth_global_lowLight_period_union
  have hscaleEvent := OneNinthPrimeScale.eventually_fixedScale_lt_k
  have hmarginEvent := eventually_oneNinth_globalRunCode_period_margin
  have hlarge := Scaling.eventually_le_nat_rpow
    (t := (1 - fcB)) (by linarith [fcBlt,fcAlt]) 16
  filter_upwards [hbudget, hnoRepeatProb, hlow, hscaleEvent, hmarginEvent,
      hlarge, Filter.eventually_ge_atTop (40000 : ℕ)]
    with k hbudget hnoRepeatProb hlow hscale hmargin hlarge hk
  classical
  intro s o hshort extraEvents hextra
  let words := o.words
  have hn := oneNinthSourceUniformCount_pos s
  let ω := o.color
  let keyWords := oneNinthGlobalRunCodeKeyWords k s
  let lowEvents := runCodePositionFlipPeriodFamily (H := 2 * k)
    (M := fixedScale k) keyWords false
  let noRepeatFalse := (oneNinthNoRepeatRichSignatures s o hn (fcG) false).biUnion
    fun σ => SparsePerturbation.targetEvent σ false
  let noRepeatTrue := (oneNinthNoRepeatRichSignatures s o hn (fcG) true).biUnion
    fun σ => SparsePerturbation.targetEvent σ true
  let noRepeatEvents := noRepeatFalse ∪ noRepeatTrue
  let p : ℝ := 2 * (k : ℝ) ^ (-fcB : ℝ)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hpHalf : p ≤ 1 / 2 := (hmargin s).2.1
  have hp1 : p ≤ 1 := hpHalf.trans (by norm_num)
  have hmultiplicity : ∀ key ∈ keyWords, ∀ a,
      (Finset.univ.filter fun j : Fin k => key j = a).card ≤ 2 := by
    intro key hkey a
    exact oneNinthGlobalRunCodeKeyWords_fiber_card_le_two s hscale key hkey a
  have hlowProb : prob (bernoulliWeight p) lowEvents ≤
      Real.exp (-p * k / 8) := by
    simpa [lowEvents, keyWords, p] using hlow s
  have hnoRepeatFalse := hnoRepeatProb s o hn false
  have hnoRepeatTrue := hnoRepeatProb s o hn true
  have hnoRepeatProbNonneg : ∀ ξ : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x) → Bool,
      0 ≤ bernoulliWeight p ξ := by
    intro ξ
    exact bernoulliWeight_nonneg hp0 hp1 ξ
  have hnoRepeatUnion := prob_union_le hnoRepeatProbNonneg noRepeatFalse noRepeatTrue
  have hnoRepeatBudget : prob (bernoulliWeight p) noRepeatEvents ≤ 1 / 4 := by
    calc
      _ ≤ prob (bernoulliWeight p) noRepeatFalse +
          prob (bernoulliWeight p) noRepeatTrue := by simpa [noRepeatEvents] using hnoRepeatUnion
      _ ≤ 1 / 8 + 1 / 8 := by
        have h0 : prob (bernoulliWeight p) noRepeatFalse ≤ 1 / 8 :=
          le_of_lt (by simpa [p] using hnoRepeatFalse)
        have h1 : prob (bernoulliWeight p) noRepeatTrue ≤ 1 / 8 :=
          le_of_lt (by simpa [p] using hnoRepeatTrue)
        exact add_le_add h0 h1
      _ = 1 / 4 := by norm_num
  have hwordpos : 0 < words.card := by
    exact Finset.card_pos.mpr ⟨_, o.word_mem 0 1⟩
  have hrichBudgetStrict := (hbudget s words hwordpos o.card_le).2.2
  -- Reserve a quarter for the new family without spending the no-repeat budget.
  have hpow : (k : ℝ) ^ (-fcB : ℝ) * k =
      (k : ℝ) ^ ((1 - fcB) : ℝ) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    calc
      _ = (k : ℝ) ^ (-fcB : ℝ) * (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (k : ℝ) ^ ((-fcB : ℝ) + 1) := by rw [Real.rpow_add hkpos]
      _ = _ := by ring_nf
  have hlowSmall : Real.exp (-p * k / 8) < 1 / 8 := by
    have harg : (4 : ℝ) ≤ p * k / 8 := by
      have hl : (16 : ℝ) ≤ (k : ℝ) ^ ((1 - fcB) : ℝ) := by simpa using hlarge
      dsimp [p]
      nlinarith only [hpow, hl]
    have hlog : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    calc
      _ ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      _ < Real.exp (-(3 * Real.log 2)) := Real.exp_lt_exp.mpr (by linarith)
      _ = _ := by
        rw [Real.exp_neg, show (3 : ℝ) = (3 : ℕ) by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
        norm_num
  have hrichSmall : 2 * ((words.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 400) < 1 / 4 := by
    simpa [p, keyWords] using hrichBudgetStrict
  have hhighSmall : 2 * ((words.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 9) < 1 / 8 := by
    have hexp : k / 400 + 1 ≤ k / 9 := by omega
    calc
      _ ≤ 2 * ((words.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 400 + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 hexp) (by positivity)
      _ = (2 * ((words.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 400)) * p := by
        rw [pow_succ, ← mul_assoc]
      _ ≤ (2 * ((words.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 400)) * (1 / 2) := by
        gcongr
      _ < _ := by linarith
  have hextraBudget : prob (bernoulliWeight p) (noRepeatEvents ∪ extraEvents) ≤ 1 / 2 := by
    exact (prob_union_le hnoRepeatProbNonneg noRepeatEvents extraEvents).trans (by
      change _ + _ ≤ (1 : ℝ) / 2
      have : prob (bernoulliWeight p) extraEvents ≤ 1 / 4 := hextra
      linarith)
  let richWords := words.filter (fun w => ∀ b : Bool,
    k ≤ 100 * (Finset.univ.filter fun j : Fin k => ω (w j) = b).card)
  have hrich : ∀ w ∈ richWords, ∀ b : Bool,
      k ≤ 100 * (Finset.univ.filter fun j : Fin k => ω (w j) = b).card := by
    intro w hw b
    exact (Finset.mem_filter.mp hw).2 b
  have hhighBudget : 2 * ((words.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 9) ≤
      2 * ((words.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 9) := le_rfl
  have hrichBudget : 2 * ((richWords.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 400) ≤
      2 * ((words.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 400) := by
    have hcards : richWords.card * keyWords.card ≤ words.card * keyWords.card :=
      Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have hcardsR : ((richWords.card * keyWords.card : ℕ) : ℝ) ≤
        ((words.card * keyWords.card : ℕ) : ℝ) := by exact_mod_cast hcards
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcardsR (by norm_num)) (pow_nonneg hp0 _)
  obtain ⟨ξ, hξlow, hξhigh, hξrich, hξextra⟩ :=
    exists_ambient_assignment_avoiding_low_high_rich_signatures
      s.mesh hn p hp0 hp1 lowEvents (noRepeatEvents ∪ extraEvents)
      (Real.exp (-p * k / 8))
      (2 * ((words.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 9))
      (2 * ((words.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 400)) (1 / 2)
      words richWords keyWords ω hshort hmultiplicity hrich hhighBudget hrichBudget
      hlowProb hextraBudget (by linarith)
  have hξnoRepeat : ξ ∉ noRepeatEvents := fun h =>
    hξextra (Finset.mem_union.mpr (Or.inl h))
  refine ⟨ξ, ⟨hξlow, ?_, ?_, ?_⟩, fun h =>
    hξextra (Finset.mem_union.mpr (Or.inr h))⟩
  · intro w hw hEligible key hkey
    change ∀ target : Bool, ∃ j, Bool.xor (ω (w j)) (ξ (key j)) ≠ target
    have hnot := hξhigh
    simp [Finset.mem_biUnion, Finset.mem_product, Finset.mem_image,
      SparsePerturbation.mem_targetEvent] at hnot
    have hmix := hnot w key hw (by simpa using hEligible)
      (by simpa [keyWords] using hkey)
    intro target
    cases target with
    | false =>
        obtain ⟨j, hj⟩ := hmix.2
        refine ⟨j, ?_⟩
        intro hx
        have heq : ω (w j) = ξ (key j) := by
          cases hf : ξ (key j) <;> simpa [Bool.xor, hf] using hx
        exact hj heq
    | true =>
        obtain ⟨j, hj⟩ := hmix.1
        refine ⟨j, ?_⟩
        rw [hj]
        simp [Bool.xor]
  · intro w hw hrich key hkey target htarget
    have hnot := hξrich
    simp [Finset.mem_biUnion, Finset.mem_image,
      SparsePerturbation.mem_targetEvent] at hnot
    have hrich' : ∀ b : Bool, k ≤ 100 * (Finset.univ.filter fun j : Fin k =>
        ω (w j) = b).card := by simpa [ω] using hrich
    have hboth := hnot w key (Finset.mem_filter.mpr ⟨hw, hrich'⟩)
      (by simpa [keyWords] using hkey)
    change ξ ∈ SparsePerturbation.targetEvent
      (fun j : Fin k => (ω (w j), key j)) target at htarget
    have hxor := (SparsePerturbation.mem_targetEvent _ _ _).mp htarget
    cases target with
    | false =>
        have heq : ∀ j, ω (w j) = ξ (key j) := by
          intro j
          have hj := hxor j
          cases hb : ξ (key j) <;> simpa [Bool.xor, hb] using hj
        obtain ⟨j, hj⟩ := hboth.2
        exact hj (heq j)
    | true =>
        have hne : ∀ j, ω (w j) ≠ ξ (key j) := by
          intro j hEq
          have hj := hxor j
          rw [hEq] at hj
          cases hb : ξ (key j) <;> simp [Bool.xor, hb] at hj
        obtain ⟨j, hj⟩ := hboth.1
        exact hne j hj
  · intro b h
    cases b with
    | false => exact hξnoRepeat (Finset.mem_union.mpr (Or.inl h))
    | true => exact hξnoRepeat (Finset.mem_union.mpr (Or.inr h))

/-- The shared flip assignment cannot make a low-light heavy-return
progression monochromatic: localizing it would force it into the avoided
all-period run-code family. This closes the low-light side of the actual
heavy-return dichotomy without changing the ambient assignment. -/
theorem oneNinth_joint_assignment_excludes_lowLight_heavyReturn
    {k : ℕ} (s : OneNinthPrimeScale k) (hk : 64 ≤ k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU ad.1 ad.2 beta j h)
    (had : ad ∈ CyclicColoring.affineProgressions s.q s.D
      (oneNinthSourceDilation k) k)
    (hlow : (lightPositions
      (fun i : Fin k => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2))
      (fixedScale k)).card < (k : ℝ) / 2)
    (ω : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label → Bool)
    (ξ : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x) → Bool)
    (hξavoid : ξ ∉ runCodePositionFlipPeriodFamily (H := 2 * k)
      (M := fixedScale k) (oneNinthGlobalRunCodeKeyWords k s) false)
    (target : Bool)
    (hmono : ξ ∈ SparsePerturbation.targetEvent
      (fun i : Fin k => (ω (literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2)),
        globalKeyOf (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
          (ad.1 + i.val • ad.2))) target) :
    False := by
  let rawKey : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ :=
    fun x => perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x
  let point : Fin k → CyclicGroup s.q s.D :=
    fun i => ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2
  let localξ := restrictGlobalKeyAssignment rawKey point ξ
  let word : Fin k → FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label :=
    fun i => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2)
  let color : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label → Bool :=
    fun x => Bool.xor (ω x) target
  have hlocal : localξ ∈ SparsePerturbation.targetEvent
      (fun i : Fin k => (color (word i), finiteKeyOf (fun z : Fin k => rawKey (point z)) i))
      false := by
    apply (SparsePerturbation.mem_targetEvent _ _ _).2
    intro i
    have hi := (SparsePerturbation.mem_targetEvent _ _ _).mp hmono i
    have hi' : Bool.xor (ω (word i))
        (ξ (globalKeyOf rawKey (point i))) = target := by
      simpa [word, rawKey, point] using hi
    change Bool.xor (color (word i))
      (localξ (finiteKeyOf (fun z : Fin k => rawKey (point z)) i)) = false
    dsimp [localξ]
    rw [restrictGlobalKeyAssignment_finiteKeyOf]
    cases hw : ω (word i) <;> cases hf : ξ (globalKeyOf rawKey (point i)) <;>
      cases target <;> simp [color, Bool.xor, hw, hf] at hi' ⊢
  have hcomponent := oneNinth_heavyReturn_monochromatic_mem_periodWord
    s hk R had color hlow localξ hlocal
  have hkey : globalKeyWord rawKey point ∈ oneNinthGlobalRunCodeKeyWords k s := by
    exact oneNinthGlobalRunCodeKeyWords_contains_affine k s
      (by simpa [rawKey, point, oneNinthSourceDilation] using had)
  have hagree : ∀ i, extendFiniteKeyAssignment
      (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
        (oneNinthSourceDilation k) x) point localξ
      (globalKeyWord rawKey point i) = ξ (globalKeyWord rawKey point i) := by
    intro i
    change extendFiniteKeyAssignment rawKey point localξ
      (globalKeyOf rawKey (point i)) = ξ (globalKeyOf rawKey (point i))
    dsimp [localξ]
    rw [extendFiniteKeyAssignment_on_point, restrictGlobalKeyAssignment_finiteKeyOf]
  have hlocalmem := runCodePositionFlipFamily_mem_of_pointwise_agree
    (globalKeyWord rawKey point) false
    (extendFiniteKeyAssignment
      (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
        (oneNinthSourceDilation k) x) point localξ) ξ hagree hcomponent
  have hperiod := runCodePositionFlipFamily_subset_periodFamily
    (H := 2 * k) (h := h)
    (oneNinthGlobalRunCodeKeyWords k s) (globalKeyWord rawKey point) hkey
    (by have hh := R.gap_le; omega) false hlocalmem
  exact hξavoid hperiod

/-- The high-light side of the heavy-return dichotomy is excluded directly
by the common signature avoidance property of the joint choice. -/
theorem oneNinth_joint_assignment_excludes_highLight_heavyReturn
    {k : ℕ} (s : OneNinthPrimeScale k) (hk : 64 ≤ k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU ad.1 ad.2 beta j h)
    (had : ad ∈ CyclicColoring.affineProgressions s.q s.D
      (oneNinthSourceDilation k) k)
    (hlight : (k : ℝ) / 2 ≤ (lightPositions
      (fun i : Fin k => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2))
      (fixedScale k)).card)
    (words : Finset (Fin k → FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label))
    (hcover : ∀ a d : CyclicGroup s.q s.D,
      oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) (by
          have hkpos : 0 < k := by omega
          exact Nat.mul_pos (pow_pos hkpos 2)
            (dilation_pos (fixedScale k) k)) a d ∈ words)
    (ω : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label → Bool)
    (ξ : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x) → Bool)
    (hhigh : ∀ w, w ∈ words → IsEligibleActualShortWord s.mesh
      (n := oneNinthSourceUniformCount s) (M := k / 2)
      (Ms := fixedScale k) (D := s.D) (k := k) (h₀ := 2 * k)
      (hn := hU) (1 / 2 : ℝ) w →
      ∀ key ∈ oneNinthGlobalRunCodeKeyWords k s, ∀ target : Bool, ∃ i,
        Bool.xor (ω (w i)) (ξ (key i)) ≠ target)
    (target : Bool)
    (hmono : ξ ∈ SparsePerturbation.targetEvent
      (fun i : Fin k => (ω (literalFullLabel s.mesh s.q s.D
        (oneNinthSourceDilation k) (oneNinthSourceUniformCount s) hU
        (ad.1 + i.val • ad.2)),
        globalKeyOf (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
          (ad.1 + i.val • ad.2))) target) :
    False := by
  have hq : 0 < s.q := by have hq := s.two_le; omega
  let word : Fin k → FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label :=
    fun i => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2)
  have hactual : IsActualShortWord s.mesh
      (n := oneNinthSourceUniformCount s) (M := k / 2) (D := s.D)
      (k := k) (h₀ := 2 * k) (hn := hU) word := by
    refine ⟨s.q, oneNinthSourceDilation k, j, h, ad.1, ad.2, beta, hq, ?_, ⟨R⟩, ?_⟩
    · have hg := R.gap_le
      omega
    · rfl
  have hEligible : IsEligibleActualShortWord s.mesh
      (n := oneNinthSourceUniformCount s) (M := k / 2)
      (Ms := fixedScale k) (D := s.D) (k := k) (h₀ := 2 * k)
      (hn := hU) (1 / 2 : ℝ) word := by
    refine ⟨?_, ?_⟩
    · simpa [word] using hactual
    · dsimp [word]
      nlinarith [hlight]
  have hwordEq : oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) (by
        have hkpos : 0 < k := by omega
        exact Nat.mul_pos (pow_pos hkpos 2)
          (dilation_pos (fixedScale k) k)) ad.1 ad.2 = word := by
    funext i
    simp [oneNinthFullLabelWord, word, nsmul_eq_mul]
  have hw : word ∈ words := hwordEq ▸ hcover ad.1 ad.2
  let rawKey : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ :=
    fun x => perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x
  let point : Fin k → CyclicGroup s.q s.D :=
    fun i => ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2
  have hkey : globalKeyWord rawKey point ∈ oneNinthGlobalRunCodeKeyWords k s := by
    exact oneNinthGlobalRunCodeKeyWords_contains_affine k s
      (by simpa [rawKey, point, oneNinthSourceDilation] using had)
  obtain ⟨i, hi⟩ := hhigh word hw hEligible (globalKeyWord rawKey point) hkey target
  have hmono' := (SparsePerturbation.mem_targetEvent _ _ _).mp hmono i
  exact hi (by simpa [word, rawKey, point, globalKeyWord] using hmono')

/-- Combining the two light-count regimes, every actual heavy-return
progression is excluded from being monochromatic under the selected ambient
assignment. This discharges the full low/high branch of the return case. -/
theorem oneNinth_joint_assignment_excludes_heavyReturn
    {k : ℕ} (s : OneNinthPrimeScale k) (hk : 64 ≤ k)
    {hU : 0 < oneNinthSourceUniformCount s}
    {ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D}
    {beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label}
    {j h : ℕ}
    (R : IsHeavyLabelReturn s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) k (k / 2) hU ad.1 ad.2 beta j h)
    (had : ad ∈ CyclicColoring.affineProgressions s.q s.D
      (oneNinthSourceDilation k) k)
    (words : Finset (Fin k → FullLabel s.D
      (Fin (oneNinthSourceUniformCount s)) s.mesh.Label))
    (hcover : ∀ a d : CyclicGroup s.q s.D,
      oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) (by
          have hkpos : 0 < k := by omega
          exact Nat.mul_pos (pow_pos hkpos 2)
            (dilation_pos (fixedScale k) k)) a d ∈ words)
    (ω : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label → Bool)
    (ξ : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x) → Bool)
    (hξavoid : ξ ∉ runCodePositionFlipPeriodFamily (H := 2 * k)
      (M := fixedScale k) (oneNinthGlobalRunCodeKeyWords k s) false)
    (hhigh : ∀ w, w ∈ words → IsEligibleActualShortWord s.mesh
      (n := oneNinthSourceUniformCount s) (M := k / 2)
      (Ms := fixedScale k) (D := s.D) (k := k) (h₀ := 2 * k)
      (hn := hU) (1 / 2 : ℝ) w →
      ∀ key ∈ oneNinthGlobalRunCodeKeyWords k s, ∀ target : Bool, ∃ i,
        Bool.xor (ω (w i)) (ξ (key i)) ≠ target)
    (target : Bool)
    (hmono : ξ ∈ SparsePerturbation.targetEvent
      (fun i : Fin k => (ω (literalFullLabel s.mesh s.q s.D
        (oneNinthSourceDilation k) (oneNinthSourceUniformCount s) hU
        (ad.1 + i.val • ad.2)),
        globalKeyOf (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
          (ad.1 + i.val • ad.2))) target) :
    False := by
  let lightCount := (lightPositions
    (fun i : Fin k => literalFullLabel s.mesh s.q s.D (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s) hU (ad.1 + i.val • ad.2))
    (fixedScale k)).card
  by_cases hlow : (lightCount : ℝ) < (k : ℝ) / 2
  · exact oneNinth_joint_assignment_excludes_lowLight_heavyReturn
      s hk R had hlow ω ξ hξavoid target hmono
  · have hhighCount : (k : ℝ) / 2 ≤ (lightCount : ℝ) := le_of_not_gt hlow
    exact oneNinth_joint_assignment_excludes_highLight_heavyReturn
      s hk R had hhighCount words hcover ω ξ hhigh target hmono

/-- Under the shared low/high-avoiding assignment, a progression that is
monochromatic after perturbation must lie on the rich side of the original
outer-coloring dichotomy. The heavy-return alternative has already been
excluded by the joint assignment lemmas. -/
theorem oneNinth_joint_mono_implies_outerRich
    {k : ℕ} (s : OneNinthPrimeScale k) (hk : 64 ≤ k)
    (o : OneNinthOuterChoice s)
    {hU : 0 < oneNinthSourceUniformCount s}
    {ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D}
    (had : ad ∈ CyclicColoring.affineProgressions s.q s.D
      (oneNinthSourceDilation k) k)
    (ξ : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x) → Bool)
    (hξavoid : ξ ∉ runCodePositionFlipPeriodFamily (H := 2 * k)
      (M := fixedScale k) (oneNinthGlobalRunCodeKeyWords k s) false)
    (hhigh : ∀ w, w ∈ o.words → IsEligibleActualShortWord s.mesh
      (n := oneNinthSourceUniformCount s) (M := k / 2)
      (Ms := fixedScale k) (D := s.D) (k := k) (h₀ := 2 * k)
      (hn := hU) (1 / 2 : ℝ) w →
      ∀ key ∈ oneNinthGlobalRunCodeKeyWords k s, ∀ target : Bool, ∃ i,
        Bool.xor (o.color (w i)) (ξ (key i)) ≠ target)
    (target : Bool)
    (hmono : ξ ∈ SparsePerturbation.targetEvent
      (fun i : Fin k => (o.color (literalFullLabel s.mesh s.q s.D
        (oneNinthSourceDilation k) (oneNinthSourceUniformCount s) hU
        (ad.1 + i.val • ad.2)),
        globalKeyOf (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
          (ad.1 + i.val • ad.2))) target) :
    ∀ b : Bool, k ≤ 100 * (Finset.univ.filter fun z : Fin k =>
      o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s) hU ad.1 ad.2 z) = b).card := by
  rcases OneNinthOuterChoice.rich_or_return s o ad.1 ad.2 with hrich | ⟨beta, j, h, R⟩
  · exact hrich
  · have hfalse := oneNinth_joint_assignment_excludes_heavyReturn s hk R had
      o.words o.word_mem o.color ξ hξavoid hhigh target hmono
    exact hfalse.elim

/-- The three-family ambient assignment excludes a monochromatic affine
progression: the outer dichotomy gives either a heavy return, excluded by the
low/high families, or a rich word, excluded by the third family. -/
theorem oneNinth_joint_choice_excludes_mono
    {k : ℕ} (s : OneNinthPrimeScale k) (hk : 64 ≤ k)
    (o : OneNinthOuterChoice s)
    {hU : 0 < oneNinthSourceUniformCount s}
    {ad : CyclicGroup s.q s.D × CyclicGroup s.q s.D}
    (had : ad ∈ CyclicColoring.affineProgressions s.q s.D
      (oneNinthSourceDilation k) k)
    (ξ : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D
        (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x) → Bool)
    (hξavoid : ξ ∉ runCodePositionFlipPeriodFamily (H := 2 * k)
      (M := fixedScale k) (oneNinthGlobalRunCodeKeyWords k s) false)
    (hhigh : ∀ w, w ∈ o.words → IsEligibleActualShortWord s.mesh
      (n := oneNinthSourceUniformCount s) (M := k / 2)
      (Ms := fixedScale k) (D := s.D) (k := k) (h₀ := 2 * k)
      (hn := hU) (1 / 2 : ℝ) w →
      ∀ key ∈ oneNinthGlobalRunCodeKeyWords k s, ∀ target : Bool, ∃ i,
        Bool.xor (o.color (w i)) (ξ (key i)) ≠ target)
    (hrichAvoid : ∀ w, w ∈ o.words →
      (∀ b : Bool, k ≤ 100 * (Finset.univ.filter fun j : Fin k =>
        o.color (w j) = b).card) →
      ∀ key ∈ oneNinthGlobalRunCodeKeyWords k s, ∀ target : Bool,
        ξ ∉ SparsePerturbation.targetEvent
          (fun j : Fin k => (o.color (w j), key j)) target)
    (target : Bool)
    (hmono : ξ ∈ SparsePerturbation.targetEvent
      (fun i : Fin k => (o.color (literalFullLabel s.mesh s.q s.D
        (oneNinthSourceDilation k) (oneNinthSourceUniformCount s) hU
        (ad.1 + i.val • ad.2)),
        globalKeyOf (fun x : CyclicGroup s.q s.D => perturbationKey s.mesh s.q s.D
          (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x)
          (ad.1 + i.val • ad.2))) target) :
    False := by
  have hrich := oneNinth_joint_mono_implies_outerRich s hk o had ξ
    hξavoid hhigh target hmono
  let rawKey : CyclicGroup s.q s.D → (Fin s.D → s.mesh.Label) × ℤ :=
    fun x => perturbationKey s.mesh s.q s.D
      (OAI.QuantitativeVanDerWaerden.dilation (fixedScale k) k) x
  let point : Fin k → CyclicGroup s.q s.D :=
    fun i => ad.1 + (i.val : CyclicGroup s.q s.D) * ad.2
  have hkey : globalKeyWord rawKey point ∈ oneNinthGlobalRunCodeKeyWords k s := by
    exact oneNinthGlobalRunCodeKeyWords_contains_affine k s
      (by simpa [rawKey, point, oneNinthSourceDilation] using had)
  let word := oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
    (oneNinthSourceUniformCount s) (by
      have hkpos : 0 < k := by omega
      exact Nat.mul_pos (pow_pos hkpos 2)
        (dilation_pos (fixedScale k) k)) ad.1 ad.2
  have hword : word ∈ o.words := by simpa [word] using o.word_mem ad.1 ad.2
  have hnot := hrichAvoid word hword hrich (globalKeyWord rawKey point)
    hkey target
  apply hnot
  simpa [word, rawKey, point, globalKeyWord, oneNinthFullLabelWord] using hmono

/-- A shared ambient assignment avoiding both no-repeat rich event families
forces a mismatch on every actual progression whose key fibers are
multiplicity-one and whose opposite-color density reaches `97/200`. -/
theorem oneNinth_joint_noRepeat_assignment_mismatch
    {k : ℕ} (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (hU : 0 < oneNinthSourceUniformCount s)
    (ξ : GlobalKeySpace (fun x : CyclicGroup s.q s.D =>
      perturbationKey s.mesh s.q s.D (oneNinthSourceDilation k) x) → Bool)
    (hfalse : ξ ∉ (oneNinthNoRepeatRichSignatures s o hU (fcG) false).biUnion
      fun σ => SparsePerturbation.targetEvent σ false)
    (htrue : ξ ∉ (oneNinthNoRepeatRichSignatures s o hU (fcG) true).biUnion
      fun σ => SparsePerturbation.targetEvent σ true)
    (a d : CyclicGroup s.q s.D)
    (hmult : ∀ key,
      (Finset.univ.filter fun j : Fin k =>
        (oneNinthProgressionSignature s o hU a d j).2 = key).card ≤ 1)
    (hrich : ∀ b : Bool, (fcG : ℝ) * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions
        (oneNinthProgressionSignature s o hU a d) b).card) :
    ∀ b : Bool, ∃ j, Bool.xor
      (oneNinthProgressionSignature s o hU a d j).1
      (ξ (oneNinthProgressionSignature s o hU a d j).2) ≠ b := by
  intro b
  cases b with
  | false =>
      exact oneNinth_noRepeat_actual_progression_has_mismatch
        s o hU ξ false hfalse a d hmult (hrich false)
  | true =>
      exact oneNinth_noRepeat_actual_progression_has_mismatch
        s o hU ξ true htrue a d hmult (hrich true)

end OAI.QuantitativeVanDerWaerden


