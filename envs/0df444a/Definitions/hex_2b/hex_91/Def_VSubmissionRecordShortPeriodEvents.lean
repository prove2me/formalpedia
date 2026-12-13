-- Prove2me | Definitions.hex_2b.hex_91.Def_VSubmissionRecordShortPeriodEvents
-- name    : VSubmissionRecordShortPeriodEvents
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:33:26.843344+00:00
-- url     : https://prove2.me/theorems/2b914aa9-30ac-5e1b-90cc-9164fb62741d
-- title:
--   Van der Waerden module Submission.Record.ShortPeriodEvents
-- statement:
--   Module `Submission.Record.ShortPeriodEvents` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_01.hex_fa.Def_VSubmissionRecordWeightedTail
import Definitions.hex_5e.hex_ba.Def_VSubmissionRecordRunCoding
import Definitions.hex_f4.hex_68.Def_VSubmissionRecordFlipCover
import Definitions.hex_62.hex_a7.Def_VSubmissionOAICombinatoricsProgressionColoringFairOuterColoring
import Definitions.hex_00.hex_3d.Def_VSubmissionOAICombinatoricsProgressionColoringOuterFamilies
import Definitions.hex_6d.hex_9b.Def_VSubmissionOAICombinatoricsProgressionColoringOuterPatternColoring
import Definitions.hex_84.hex_2c.Def_VSubmissionOAICombinatoricsProgressionColoringRecordedSupport
import Definitions.hex_2a.hex_de.Def_VSubmissionOAICombinatoricsProgressionColoringEligiblePatternTests
import Definitions.hex_06.hex_c8.Def_VSubmissionOAICombinatoricsProgressionColoringOuterBalanced
import Definitions.hex_61.hex_6e.Def_VSubmissionOAICombinatoricsProgressionColoringEligibleOuterColoring
import Definitions.hex_2e.hex_57.Def_VSubmissionRecordShortPeriodIncidence
import Definitions.hex_ca.hex_be.Def_VSubmissionRecordRunGeometry
import Definitions.hex_0e.hex_9f.Def_VSubmissionRecordKeyTwo
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

open scoped BigOperators

/-- Finite subtype encoding of the keys actually used by a progression. -/
abbrev FiniteKeyImage {Key : Type*} [DecidableEq Key] {k : ℕ}
    (key : Fin k → Key) := {a : Key // a ∈ Finset.univ.image key}

def finiteKeyOf {Key : Type*} [DecidableEq Key] {k : ℕ}
    (key : Fin k → Key) (i : Fin k) : FiniteKeyImage key :=
  ⟨key i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- Forgetting the finite-image subtype encoding turns a certificate keyset
into the literal image of exactly those progression positions it selects.
This is the bridge needed when applying literal-keyset arrangement counts to
rich-flip certificates. -/
theorem finiteKeyImage_val_image_eq {Key : Type*} [DecidableEq Key] {k : ℕ}
    (key : Fin k → Key) (S : Finset (FiniteKeyImage key)) :
    S.image Subtype.val =
      (Finset.univ.filter fun i : Fin k => finiteKeyOf key i ∈ S).image key := by
  classical
  ext a
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨ξ, hξ, rfl⟩
    rcases (Finset.mem_image.mp ξ.property) with ⟨i, -, hkey⟩
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hkey⟩
    have hξ' : finiteKeyOf key i = ξ := Subtype.ext hkey
    rw [hξ']
    exact hξ
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, hka⟩
    apply Finset.mem_image.mpr
    refine ⟨finiteKeyOf key i, Finset.mem_filter.mp hi |>.2, ?_⟩
    exact hka

theorem finiteKeyOf_fiber_card_eq {Key : Type*} [DecidableEq Key] {k : ℕ}
    (key : Fin k → Key) (a : FiniteKeyImage key) :
    (Finset.univ.filter fun i => finiteKeyOf key i = a).card =
      (Finset.univ.filter fun i => key i = a.val).card := by
  have hiff (i : Fin k) : finiteKeyOf key i = a ↔ key i = a.val := by
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  have hset : (Finset.univ.filter fun i => finiteKeyOf key i = a) =
      (Finset.univ.filter fun i => key i = a.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff i
  rw [hset]

theorem finiteKeyOf_fiber_card_le_two {Key : Type*} [DecidableEq Key] {k : ℕ}
    (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun i => key i = a).card ≤ 2) :
    ∀ a : FiniteKeyImage key,
      (Finset.univ.filter fun i => finiteKeyOf key i = a).card ≤ 2 := by
  intro a
  rw [finiteKeyOf_fiber_card_eq]
  exact hmult a.val

/-- Rich finite-image signatures inherit the box-return gcd split from their
raw literal keys: equality in the subtype image reflects equality of values. -/
theorem rich_flip_certificate_or_finiteKeyOf_box_return_gcd
    {Box Band : Type*} [Fintype Box] [DecidableEq Box] [DecidableEq Band]
    {k : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (rawKey : Fin k → Box × Band)
    (σ : SparsePerturbation.Signature (FiniteKeyImage rawKey) k) (b : Bool)
    (hkey : ∀ i, (σ i).2 = finiteKeyOf rawKey i)
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (γ θ : ℝ) (hθ0 : 0 ≤ θ) (hθγ : θ ≤ γ)
    (hrich : γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card) :
    let h := Finset.univ.gcd (fun q : Fin k × Fin k =>
      if q.1.val ≤ q.2.val ∧ (rawKey q.1).1 = (rawKey q.2).1
      then q.2.val - q.1.val else 0)
    (∃ S : Finset (FiniteKeyImage rawKey),
      S ⊆ collisionOppositeKeys σ b
        (collisionPositionKeys σ (residueCollisionPositions (h := h) (fun j => (σ j).2))) ∧
      S.card = Nat.ceil (θ * (k : ℝ)) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ Nat.ceil (θ * (k : ℝ))) ∨
    Nat.ceil ((γ - θ) * (k : ℝ)) ≤ (SparsePerturbation.oppositeKeys σ b).card := by
  have hraw : ∀ i j, (σ i).2 = (σ j).2 → rawKey i = rawKey j := by
    intro i j heq
    have hi := congrArg Subtype.val (hkey i)
    have hj := congrArg Subtype.val (hkey j)
    calc
      rawKey i = ((σ i).2).val := hi.symm
      _ = ((σ j).2).val := congrArg Subtype.val heq
      _ = rawKey j := hj
  exact rich_flip_certificate_or_box_return_gcd_of_richness
    p hp hp1 σ b rawKey hraw hmult γ θ hθ0 hθγ hrich

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The literal multiplicity of a label, including multiplicity zero for labels
not in the word. -/
def wordMultiplicity {k : ℕ} (word : Fin k → L) (b : L) : ℕ :=
  (Finset.univ.filter fun j => word j = b).card

/-- The third-family support: positive light occurrences only. -/
def lightSupport {k : ℕ} (word : Fin k → L) (M : ℕ) : Finset L :=
  (Finset.univ.image word).filter fun b => M * wordMultiplicity word b ≤ k

/-- The positions whose labels are light for the third event family. -/
def lightPositions {k : ℕ} (word : Fin k → L) (M : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j => M * wordMultiplicity word (word j) ≤ k

/-- Labels occurring above the light cutoff, and the positions they cover. -/
def heavySupport {k : ℕ} (word : Fin k → L) (M : ℕ) : Finset L :=
  (Finset.univ.image word).filter fun b => k < M * wordMultiplicity word b

def heavyPositions {k : ℕ} (word : Fin k → L) (M : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j => k < M * wordMultiplicity word (word j)

omit [Fintype L] in
theorem mem_heavySupport_iff {k Ms : ℕ} (word : Fin k → L) (i : Fin k) :
    word i ∈ heavySupport word Ms ↔
      k < Ms * wordMultiplicity word (word i) := by
  have himage : word i ∈ Finset.univ.image word :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  change word i ∈ (Finset.univ.image word).filter
      (fun b => k < Ms * wordMultiplicity word b) ↔ _
  rw [Finset.mem_filter]
  simp [himage]

omit [Fintype L] in
theorem heavy_positions_eq_support_filter {k : ℕ} (word : Fin k → L) (M : ℕ) :
    (Finset.univ.filter fun j : Fin k => word j ∈ heavySupport word M) =
      heavyPositions word M := by
  ext j
  simp [heavySupport, heavyPositions]

omit [Fintype L] in
theorem light_heavy_positions_card_add {k : ℕ} (word : Fin k → L) (M : ℕ) :
    (lightPositions word M).card + (heavyPositions word M).card = k := by
  have hcover : lightPositions word M ∪ heavyPositions word M = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      lightPositions, heavyPositions]
    constructor
    · intro _
      trivial
    · intro _
      exact le_or_gt _ _
  have hdisj : Disjoint (lightPositions word M) (heavyPositions word M) := by
    apply Finset.disjoint_left.mpr
    intro j hjl hjh
    have hl := (Finset.mem_filter.mp hjl).2
    have hh := (Finset.mem_filter.mp hjh).2
    exact (not_lt_of_ge hl) hh
  rw [← Finset.card_union_of_disjoint hdisj, hcover]
  simp

omit [Fintype L] in
/-- A word with fewer than half its positions light has at least `k/4`
distinct heavy labels, provided no label repeats more than twice. This is the
entropy input for the low-light run-code cover. -/
theorem heavy_support_card_gt_quarter {k Ms : ℕ} (word : Fin k → L)
    (hmult : ∀ b, wordMultiplicity word b ≤ 2)
    (hlow : (lightPositions word Ms).card < (k : ℝ) / 2) :
    (k : ℝ) / 4 < (heavySupport word Ms).card := by
  have hsplit := light_heavy_positions_card_add word Ms
  have hlightNat : 2 * (lightPositions word Ms).card < k := by
    exact_mod_cast (show (2 : ℝ) * (lightPositions word Ms).card < k by
      nlinarith [hlow])
  have hheavy : (heavyPositions word Ms).card ≤ 2 * (heavySupport word Ms).card := by
    apply covered_labels_card_lower_bound word (heavySupport word Ms)
    · rw [← heavy_positions_eq_support_filter]
    · intro b _
      exact hmult b
  have hfinalNat : k < 4 * (heavySupport word Ms).card := by
    omega
  have hfinalReal : (k : ℝ) < 4 * (heavySupport word Ms).card := by
    exact_mod_cast hfinalNat
  nlinarith

omit [Fintype L] in
/-- Summing light-label multiplicities counts exactly the light positions,
so the formal eligibility condition is the `k_L ≥ δ k` condition in the
source argument. -/
theorem light_positions_count {k : ℕ} (word : Fin k → L) (M : ℕ) :
    (∑ b ∈ lightSupport word M, (wordMultiplicity word b : ℝ)) =
      (lightPositions word M).card := by
  classical
  have hnat :
      (∑ b ∈ lightSupport word M, wordMultiplicity word b) =
        (Finset.univ.filter fun j : Fin k => word j ∈ lightSupport word M).card := by
    simp only [wordMultiplicity]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun j : Fin k => word j ∈ lightSupport word M) =
        lightPositions word M := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lightPositions]
    constructor
    · intro hj
      exact (Finset.mem_filter.mp hj).2
    · intro hj
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩
  rw [← hfilter]
  exact_mod_cast hnat

omit [Fintype L] in
theorem lightSupport_card_le {k : ℕ} (word : Fin k → L) (M : ℕ) :
    (lightSupport word M).card ≤ k := by
  unfold lightSupport
  calc
    _ ≤ (Finset.univ.image word).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
    _ = k := by simp

noncomputable def shortBad {k : ℕ} (word : Fin k → L) (M : ℕ) (ε : ℝ) :
    Finset (L → Bool) := weightedBad (lightSupport word M) (fun b => wordMultiplicity word b) ε

/-- Prescribing colors on `s` distinct labels costs exactly one fair bit per
label. The low-light entropy argument applies this to the heavy-label set. -/
theorem fair_color_cylinder_probability (s : Finset L) (color : L → Bool) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2))
      (FiniteProbability.cylinder s color) = (1 / 2 : ℝ) ^ s.card := by
  rw [FiniteProbability.prob_bernoulli_cylinder]
  calc
    _ = ∏ _x ∈ s, (1 / 2 : ℝ) := by
      apply Finset.prod_congr rfl
      intro x hx
      cases color x <;> norm_num
    _ = _ := by simp

/-- Under a flip bias at most one half, any fixed prescription on `s`
distinct coordinates has probability at most `(1-p)^|s|`. -/
theorem biased_color_cylinder_probability_le (p : ℝ) (hp : 0 ≤ p)
    (hpHalf : p ≤ 1 / 2) (s : Finset L) (color : L → Bool) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (FiniteProbability.cylinder s color) ≤ (1 - p) ^ s.card := by
  rw [FiniteProbability.prob_bernoulli_cylinder]
  calc
    _ ≤ ∏ _x ∈ s, (1 - p) := by
      apply Finset.prod_le_prod
      · intro x hx
        cases color x
        · simp
          linarith [hpHalf]
        · simp
          exact hp
      · intro x hx
        cases color x
        · simp
        · simp
          linarith [hpHalf]
    _ = _ := by simp

/-- Positions labeled by a given heavy-label support. -/
def runCodeHeavyPositions {k : ℕ} (word : Fin k → L) (s : Finset L) :
    Finset (Fin k) := Finset.univ.filter fun i => word i ∈ s

omit [Fintype L] in
/-- In the low-light case, more than half the positions belong to heavy
labels, so every exact heavy run code has macroscopic position support. -/
theorem runCodeHeavyPositions_large_of_lowLight {k M : ℕ}
    (word : Fin k → L) (hlow : (lightPositions word M).card < (k : ℝ) / 2) :
    2 * (runCodeHeavyPositions word (heavySupport word M)).card > k := by
  have hsplit := light_heavy_positions_card_add word M
  have hlight : 2 * (lightPositions word M).card < k := by
    exact_mod_cast (show (2 : ℝ) * (lightPositions word M).card < k by
      nlinarith [hlow])
  have hheavy : k < 2 * (heavyPositions word M).card := by omega
  simpa [runCodeHeavyPositions, heavy_positions_eq_support_filter] using hheavy

/-- Distinct perturbation keys touched by those heavy positions. -/
def runCodeKeySupport {Key : Type*} [DecidableEq Key] {k : ℕ}
    (word : Fin k → L) (key : Fin k → Key) (s : Finset L) : Finset Key :=
  (runCodeHeavyPositions word s).image key

/-- Flip assignments that send every heavy run to the requested final bit. -/
noncomputable def runCodeFlipEvent {Key : Type*} [Fintype Key] [DecidableEq Key]
    {h k M : ℕ} (word : Fin k → L) (key : Fin k → Key) (s : Finset L)
    (code : ColoredRunDescriptions h k M) (target : Bool) : Finset (Key → Bool) := by
  classical
  exact Finset.univ.filter fun ξ =>
    ∀ i b, word i ∈ s → HasRunColor code i b →
      ξ (key i) = if b = target then false else true

/-- The union of flip events over all run descriptors covering the prescribed
heavy-position support. -/
noncomputable def runCodeCoveredFlipFamily {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M : ℕ} (word : Fin k → L) (key : Fin k → Key)
    (s : Finset L) (target : Bool) : Finset (Key → Bool) := by
  classical
  let codes := Finset.univ.filter fun code : ColoredRunDescriptions h k M =>
    ∀ i, word i ∈ s → ∃ b, HasRunColor code i b
  exact codes.biUnion fun code => runCodeFlipEvent word key s code target

/-- Colorings that agree with a run descriptor on all its heavy positions. -/
noncomputable def runCodeAgreementEvent {h k M : ℕ} (word : Fin k → L) (s : Finset L)
    (code : ColoredRunDescriptions h k M) : Finset (L → Bool) := by
  classical
  exact Finset.univ.filter fun ω => ∀ i b, word i ∈ s → HasRunColor code i b → ω (word i) = b

omit [Fintype L] [DecidableEq L] in
/-- An exact code records a color at every position whose label is in its
specified support. -/
theorem runCode_positions_covered_of_exactColors {h k M : ℕ}
    (word : Fin k → L) (s : Finset L) (code : ColoredRunDescriptions h k M)
    (color : L → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔ word i ∈ s ∧ color (word i) = b) :
    ∀ i, word i ∈ s → ∃ b, HasRunColor code i b := by
  intro i hi
  exact ⟨color (word i), (hcode i (color (word i))).2 ⟨hi, rfl⟩⟩

def flipColor (base flip : Bool) : Bool := if flip then !base else base

theorem flipColor_eq_target_iff (base flip target : Bool) :
    flipColor base flip = target ↔
      flip = (if base = target then false else true) := by
  cases base <;> cases flip <;> cases target <;> simp [flipColor]

omit [Fintype L] in
/-- Exact run colors force the prescribed flip bits whenever the resulting
color is the target color on the heavy support. -/
theorem runCodeFlipEvent_of_exactColors {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M : ℕ} (word : Fin k → L) (key : Fin k → Key)
    (s : Finset L) (code : ColoredRunDescriptions h k M) (color : L → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔ word i ∈ s ∧ color (word i) = b)
    (target : Bool) (ξ : Key → Bool)
    (hmono : ∀ i, word i ∈ s → flipColor (color (word i)) (ξ (key i)) = target) :
    ξ ∈ runCodeFlipEvent word key s code target := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro i b hi hb
  have hcolor := (hcode i b).1 hb
  have hflip := (flipColor_eq_target_iff (color (word i)) (ξ (key i)) target).mp
    (hmono i hi)
  simpa [hcolor.2] using hflip

omit [Fintype L] in
/-- An exact-color bad assignment belongs to the union over all covering
run descriptors. -/
theorem runCodeFlipEvent_mem_coveredFamily {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M : ℕ} (word : Fin k → L) (key : Fin k → Key)
    (s : Finset L) (code : ColoredRunDescriptions h k M) (color : L → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔ word i ∈ s ∧ color (word i) = b)
    (target : Bool) (ξ : Key → Bool)
    (hmono : ∀ i, word i ∈ s → flipColor (color (word i)) (ξ (key i)) = target) :
    ξ ∈ runCodeCoveredFlipFamily (h := h) (k := k) (M := M)
      word key s target := by
  classical
  change ξ ∈ (Finset.univ.filter fun c : ColoredRunDescriptions h k M =>
    ∀ i, word i ∈ s → ∃ b, HasRunColor c i b).biUnion
      (fun c => runCodeFlipEvent word key s c target)
  apply Finset.mem_biUnion.mpr
  refine ⟨code, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    runCodeFlipEvent_of_exactColors word key s code color hcode target ξ hmono⟩
  exact runCode_positions_covered_of_exactColors word s code color hcode

/-- A code covers every label in its heavy support if it assigns a color at
some position carrying that label. -/
def runCodeCovers {h k M : ℕ} (word : Fin k → L) (s : Finset L)
    (code : ColoredRunDescriptions h k M) : Prop :=
  ∀ a ∈ s, ∃ i, word i = a ∧ ∃ b, HasRunColor code i b

omit [Fintype L] [DecidableEq L] in
/-- An exact run-code theorem guarantees that every label in the support is
covered by its recorded color at an occurrence. -/
theorem runCodeCovers_of_exactColors {h k M : ℕ} (word : Fin k → L)
    (s : Finset L) (code : ColoredRunDescriptions h k M) (color : L → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔ word i ∈ s ∧ color (word i) = b)
    (hocc : ∀ a ∈ s, ∃ i, word i = a) : runCodeCovers word s code := by
  intro a ha
  obtain ⟨i, hi⟩ := hocc a ha
  have hiS : word i ∈ s := by simpa [hi] using ha
  exact ⟨i, hi, color a, (hcode i (color a)).2 ⟨hiS, by simp [hi]⟩⟩

/-- Each covered run code prescribes a definite color on every heavy label;
its matching event therefore costs at least one fair bit per such label. -/
theorem runCode_agreement_probability_le {h k M : ℕ} (word : Fin k → L)
    (s : Finset L) (code : ColoredRunDescriptions h k M)
    (hcovers : runCodeCovers word s code) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2))
      (runCodeAgreementEvent word s code) ≤ (1 / 2 : ℝ) ^ s.card := by
  classical
  let target : L → Bool := fun a =>
    if ha : a ∈ s then
      Classical.choose ((Classical.choose_spec (hcovers a ha)).2)
    else false
  have htarget : ∀ a ∈ s, ∃ i, word i = a ∧ HasRunColor code i (target a) := by
    intro a ha
    dsimp [target]
    simp only [dif_pos ha]
    exact ⟨Classical.choose (hcovers a ha),
      (Classical.choose_spec (hcovers a ha)).1,
      Classical.choose_spec ((Classical.choose_spec (hcovers a ha)).2)⟩
  have hsub : runCodeAgreementEvent word s code ⊆
      FiniteProbability.cylinder s target := by
    intro ω hω
    have hω' : ∀ i b, word i ∈ s → HasRunColor code i b → ω (word i) = b :=
      (Finset.mem_filter.mp hω).2
    rw [FiniteProbability.mem_cylinder]
    intro a ha
    obtain ⟨i, hi, hc⟩ := htarget a ha
    have hwi : word i ∈ s := by simpa [hi] using ha
    have heq := hω' i (target a) hwi hc
    simpa [hi] using heq
  calc
    _ ≤ FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2))
        (FiniteProbability.cylinder s target) :=
      FiniteProbability.prob_mono
        (FiniteProbability.bernoulliWeight_nonneg (by norm_num) (by norm_num)) hsub
    _ = (1 / 2 : ℝ) ^ s.card := fair_color_cylinder_probability s target

omit [Fintype L] in
/-- In the low-light branch, multiplicity-two key fibers leave at least a
quarter of the progression length in distinct keys on the heavy positions. -/
theorem runCode_heavy_key_support_gt_quarter {Key : Type*} [DecidableEq Key]
    {k Ms : ℕ} (word : Fin k → L) (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun j => key j = a).card ≤ 2)
    (hlow : (lightPositions word Ms).card < (k : ℝ) / 2) :
    (k : ℝ) / 4 <
      (runCodeKeySupport word key (heavySupport word Ms)).card := by
  have hsplit := light_heavy_positions_card_add word Ms
  have hlight : 2 * (lightPositions word Ms).card < k := by
    exact_mod_cast (show (2 : ℝ) * (lightPositions word Ms).card < k by
      nlinarith [hlow])
  have hheavy : k < 2 * (heavyPositions word Ms).card := by omega
  have hpositions := card_le_two_mul_keys key hmult (heavyPositions word Ms)
  have hkeys : (heavyPositions word Ms).card ≤
      2 * (runCodeKeySupport word key (heavySupport word Ms)).card := by
    simpa [runCodeKeySupport, runCodeHeavyPositions,
      heavy_positions_eq_support_filter] using hpositions
  have hquarter : k < 4 * (runCodeKeySupport word key (heavySupport word Ms)).card := by
    omega
  have hquarterR : (k : ℝ) <
      4 * (runCodeKeySupport word key (heavySupport word Ms)).card := by
    exact_mod_cast hquarter
  nlinarith

omit [Fintype L] in
/-- The elementary Bernoulli estimate converting a fixed-coordinate bound
into exponential form. -/
theorem one_sub_pow_le_exp_neg {p : ℝ} (hpHalf : p ≤ 1 / 2)
    (n : ℕ) : (1 - p) ^ n ≤ Real.exp (-p * n) := by
  have hpos : 0 < 1 - p := by linarith
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hlog' : Real.log (1 - p) ≤ -p := by linarith
  have hbase : 1 - p ≤ Real.exp (-p) := by
    have h := Real.exp_le_exp.mpr hlog'
    rw [Real.exp_log hpos] at h
    exact h
  calc
    (1 - p) ^ n ≤ Real.exp (-p) ^ n :=
      pow_le_pow_left₀ (by linarith) hbase n
    _ = Real.exp (-p * n) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

omit [Fintype L] in
/-- Matching all heavy-run color prescriptions after a random flip requires
one prescribed bit on every distinct key touched by those runs. -/
theorem runCode_flip_probability_le {Key : Type*} [Fintype Key] [DecidableEq Key]
    {h k M : ℕ} (word : Fin k → L) (key : Fin k → Key) (s : Finset L)
    (code : ColoredRunDescriptions h k M) (target : Bool) (p : ℝ)
    (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hposcovers : ∀ i, word i ∈ s → ∃ b, HasRunColor code i b) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (runCodeFlipEvent word key s code target) ≤
        (1 - p) ^ (runCodeKeySupport word key s).card := by
  classical
  let pos := runCodeHeavyPositions word s
  let support := pos.image key
  have hchoose : ∀ a, a ∈ support →
      ∃ i, i ∈ pos ∧ key i = a ∧ ∃ b, HasRunColor code i b := by
    intro a ha
    obtain ⟨i, hi, hkey⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb⟩ := hposcovers i (Finset.mem_filter.mp hi).2
    exact ⟨i, hi, hkey, b, hb⟩
  let prescribed : Key → Bool := fun a =>
    if ha : a ∈ support then
      let i := Classical.choose (hchoose a ha)
      let hb := (Classical.choose_spec (hchoose a ha)).2.2
      let b := Classical.choose hb
      if b = target then false else true
    else false
  have hsub : runCodeFlipEvent word key s code target ⊆
      FiniteProbability.cylinder support prescribed := by
    intro ξ hξ
    have hξ' : ∀ i b, word i ∈ s → HasRunColor code i b →
        ξ (key i) = (if b = target then false else true) :=
      (Finset.mem_filter.mp hξ).2
    rw [FiniteProbability.mem_cylinder]
    intro a ha
    let i := Classical.choose (hchoose a ha)
    have hi := Classical.choose_spec (hchoose a ha)
    let b := Classical.choose hi.2.2
    have hb := Classical.choose_spec hi.2.2
    have hflip := hξ' i b (Finset.mem_filter.mp hi.1).2 hb
    rw [hi.2.1] at hflip
    dsimp [prescribed]
    simp only [dif_pos ha]
    exact hflip
  calc
    _ ≤ FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (FiniteProbability.cylinder support prescribed) :=
      FiniteProbability.prob_mono
        (FiniteProbability.bernoulliWeight_nonneg hp (by linarith)) hsub
    _ ≤ (1 - p) ^ support.card :=
      biased_color_cylinder_probability_le p hp hpHalf support prescribed

omit [Fintype L] in
/-- Uniform low-light bound for any descriptor that covers every heavy
position, without requiring that it came from a particular outer coloring. -/
theorem low_light_runCode_flip_probability_le_of_cover {Key : Type*} [Fintype Key]
    [DecidableEq Key] {k Ms h M : ℕ} (word : Fin k → L) (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun j => key j = a).card ≤ 2)
    (code : ColoredRunDescriptions h k M) (target : Bool) (p : ℝ)
    (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hlow : (lightPositions word Ms).card < (k : ℝ) / 2)
    (hposcovers : ∀ i, word i ∈ heavySupport word Ms →
      ∃ b, HasRunColor code i b) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (runCodeFlipEvent word key (heavySupport word Ms) code target) ≤
        Real.exp (-p * (k : ℝ) / 4) := by
  let support := runCodeKeySupport word key (heavySupport word Ms)
  have hsize := runCode_heavy_key_support_gt_quarter word key hmult hlow
  calc
    _ ≤ (1 - p) ^ support.card := by
      simpa [support] using runCode_flip_probability_le word key
        (heavySupport word Ms) code target p hp hpHalf hposcovers
    _ ≤ Real.exp (-p * support.card) :=
      one_sub_pow_le_exp_neg hpHalf support.card
    _ ≤ Real.exp (-p * (k : ℝ) / 4) := by
      apply Real.exp_le_exp.mpr
      have hprod : 0 ≤ p * ((support.card : ℝ) - (k : ℝ) / 4) :=
        mul_nonneg hp (by linarith [hsize])
      nlinarith

omit [Fintype L] in
/-- The exact-color version: a code describing the heavy labels of a
coloring automatically covers every heavy position. -/
theorem low_light_runCode_flip_probability_le {Key : Type*} [Fintype Key]
    [DecidableEq Key] {k Ms h M : ℕ} (word : Fin k → L) (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun j => key j = a).card ≤ 2)
    (code : ColoredRunDescriptions h k M) (target : Bool) (p : ℝ)
    (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hlow : (lightPositions word Ms).card < (k : ℝ) / 2)
    (color : L → Bool)
    (hcode : ∀ i b, HasRunColor code i b ↔
      word i ∈ heavySupport word Ms ∧ color (word i) = b) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (runCodeFlipEvent word key (heavySupport word Ms) code target) ≤
        Real.exp (-p * (k : ℝ) / 4) := by
  apply low_light_runCode_flip_probability_le_of_cover word key hmult code target p hp hpHalf hlow
  exact runCode_positions_covered_of_exactColors word (heavySupport word Ms) code color hcode

omit [Fintype L] in
/-- A union bound over all covering run descriptors costs exactly their finite
code count on top of the single-descriptor low-light tail. -/
theorem low_light_runCode_family_probability_le {Key : Type*} [Fintype Key]
    [DecidableEq Key] {h k M Ms : ℕ} (word : Fin k → L) (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun j => key j = a).card ≤ 2)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hlow : (lightPositions word Ms).card < (k : ℝ) / 2) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (runCodeCoveredFlipFamily (h := h) (k := k) (M := M)
        word key (heavySupport word Ms) target) ≤
        ((2 * h * k * k + 1) ^ M : ℝ) *
          Real.exp (-p * (k : ℝ) / 4) := by
  classical
  let codes := Finset.univ.filter fun code : ColoredRunDescriptions h k M =>
    ∀ i, word i ∈ heavySupport word Ms → ∃ b, HasRunColor code i b
  change FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
    (codes.biUnion fun code => runCodeFlipEvent word key (heavySupport word Ms) code target) ≤ _
  have hunion := FiniteProbability.prob_biUnion_le
    (FiniteProbability.bernoulliWeight_nonneg hp (by linarith)) codes
    (fun code => runCodeFlipEvent word key (heavySupport word Ms) code target)
  have hterms : ∀ code ∈ codes,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (runCodeFlipEvent word key (heavySupport word Ms) code target) ≤
          Real.exp (-p * (k : ℝ) / 4) := by
    intro code hc
    exact low_light_runCode_flip_probability_le_of_cover word key hmult code target
      p hp hpHalf hlow (Finset.mem_filter.mp hc).2
  have hsum := Finset.sum_le_sum fun code hc => hterms code hc
  have hcardNat : codes.card ≤ Fintype.card (ColoredRunDescriptions h k M) := by
    simpa using (Finset.card_le_univ codes)
  have hcard : (codes.card : ℝ) ≤ ((2 * h * k * k + 1) ^ M : ℝ) := by
    calc
      (codes.card : ℝ) ≤ Fintype.card (ColoredRunDescriptions h k M) :=
        Nat.cast_le.mpr hcardNat
      _ = ((2 * h * k * k + 1) ^ M : ℝ) := by
        exact_mod_cast coloredRunDescriptions_card h k M
  calc
    _ ≤ ∑ code ∈ codes,
        FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
          (runCodeFlipEvent word key (heavySupport word Ms) code target) := hunion
    _ ≤ ∑ _code ∈ codes, Real.exp (-p * (k : ℝ) / 4) := hsum
    _ = (codes.card : ℝ) * Real.exp (-p * (k : ℝ) / 4) := by simp
    _ ≤ ((2 * h * k * k + 1) ^ M : ℝ) *
          Real.exp (-p * (k : ℝ) / 4) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

/-- The geometric short-return theorem supplies the exact heavy-label run
code needed by the low-light random-flip estimate. This is the first direct
composition of the affine return geometry with the descriptor event bound. -/
theorem shortPeriod_low_light_runCode_flip_probability_le
    {mesh : AdaptiveMesh} {q D lam Ucount k M Ms j h : ℕ} {hU : 0 < Ucount}
    {a d : CyclicGroup q D}
    {beta : (Fin D → Fin Ucount) × (Fin D → mesh.Label)}
    (R : IsHeavyLabelReturn mesh q D lam Ucount k M hU a d beta j h)
    {Key : Type*} [DecidableEq Key]
    (key : Fin k → Key)
    (hmult : ∀ t, (Finset.univ.filter fun i => key i = t).card ≤ 2)
    (hq : 0 < q)
    (hwidth : 1 / (Ucount : ℝ) ≤ mesh.H)
    (hUhalf : 1 / (Ucount : ℝ) ≤ 1 / 2)
    (hySmall : 8 * (M : ℝ) * mesh.H < 1)
    (hbox : 2 * mesh.H * ((k : ℝ) + 1) < 1)
    (color : (Fin D → Fin Ucount) × (Fin D → mesh.Label) → Bool)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hlow : (lightPositions
      (fun i : Fin k => literalFullLabel mesh q D lam Ucount hU (a + i.val • d))
      Ms).card < (k : ℝ) / 2) :
    ∃ code : ColoredRunDescriptions h k Ms,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (runCodeFlipEvent
          (fun i : Fin k => literalFullLabel mesh q D lam Ucount hU (a + i.val • d))
          (finiteKeyOf key)
          (heavySupport
            (fun i : Fin k => literalFullLabel mesh q D lam Ucount hU (a + i.val • d)) Ms)
          code target) ≤ Real.exp (-p * (k : ℝ) / 4) := by
  let word : Fin k → (Fin D → Fin Ucount) × (Fin D → mesh.Label) :=
    fun i => literalFullLabel mesh q D lam Ucount hU (a + i.val • d)
  obtain ⟨code, hcode₀⟩ := IsHeavyLabelReturn.shortPeriod_heavyColorCode R
    hq hwidth hUhalf hySmall hbox color Ms
  have hcode : ∀ i b, HasRunColor code i b ↔
      word i ∈ heavySupport word Ms ∧ color (word i) = b := by
    intro i b
    have h := hcode₀ i b
    simpa [word, mem_heavySupport_iff, wordMultiplicity] using h
  refine ⟨code, ?_⟩
  exact low_light_runCode_flip_probability_le word (finiteKeyOf key)
    (finiteKeyOf_fiber_card_le_two key hmult) code target p hp hpHalf
    hlow color hcode

/-- The entire run-descriptor union bound for an actual affine progression,
using its geometric two-fold perturbation-key fiber estimate. -/
theorem actual_shortPeriod_low_light_runCode_family_probability_le
    {mesh : AdaptiveMesh} {P e D dilation Ucount k h Ms : ℕ}
    {hU : 0 < Ucount} (hP : P.Prime) (hk : k ≤ P)
    (hunit : Nat.Coprime dilation ((P ^ e) ^ D))
    (hsmall : 2 * (k : ℝ) * mesh.H < 1) {a d : CyclicGroup (P ^ e) D}
    (hd : d ≠ 0) (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hlow : (lightPositions
      (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
        (a + i.val • d)) Ms).card < (k : ℝ) / 2) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (runCodeCoveredFlipFamily (h := h) (k := k) (M := Ms)
        (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
          (a + i.val • d))
        (finiteKeyOf (fun i : Fin k => perturbationKey mesh (P ^ e) D dilation
          (a + (i.val : CyclicGroup (P ^ e) D) * d)))
        (heavySupport (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
          (a + i.val • d)) Ms) target) ≤
      ((2 * h * k * k + 1) ^ Ms : ℝ) * Real.exp (-p * (k : ℝ) / 4) := by
  have hmult := perturbationKey_fin_fiber_card_le_two mesh hP hk hunit hsmall a d hd
  exact low_light_runCode_family_probability_le
    (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
      (a + i.val • d))
    (finiteKeyOf (fun i : Fin k => perturbationKey mesh (P ^ e) D dilation
      (a + (i.val : CyclicGroup (P ^ e) D) * d)))
    (finiteKeyOf_fiber_card_le_two
      (fun i : Fin k => perturbationKey mesh (P ^ e) D dilation
        (a + (i.val : CyclicGroup (P ^ e) D) * d)) hmult)
    target p hp hpHalf hlow

/-- If the logarithmic entropy of all run descriptors is at most half the
fixed-code tail exponent, the complete descriptor union retains an
exponential tail. This is the scalar inequality needed before counting
possible key words. -/
theorem runCode_descriptor_entropy_absorb (h k M : ℕ) (p : ℝ)
    (hmargin : (M : ℝ) * Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤ p * k / 8) :
    ((2 * h * k * k + 1 : ℕ) : ℝ) ^ M * Real.exp (-p * k / 4) ≤
      Real.exp (-p * k / 8) := by
  have hN : (0 : ℝ) < (2 * h * k * k + 1 : ℕ) := by positivity
  have hpow : ((2 * h * k * k + 1 : ℕ) : ℝ) ^ M =
      Real.exp ((M : ℝ) * Real.log ((2 * h * k * k + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_log (pow_pos hN M), Real.log_pow]
  rw [hpow, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- The aggregate entropy condition includes both the number of key words and
all run descriptors, yielding the same exponential remainder. -/
theorem runCode_total_entropy_absorb (N h k M : ℕ) (p : ℝ) (hN : 0 < N)
    (hmargin : Real.log (N : ℝ) + (M : ℝ) *
      Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) ≤ p * k / 8) :
    (N : ℝ) * ((2 * h * k * k + 1 : ℕ) : ℝ) ^ M * Real.exp (-p * k / 4) ≤
      Real.exp (-p * k / 8) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hDpos : (0 : ℝ) < ((2 * h * k * k + 1 : ℕ) : ℝ) := by positivity
  have hpow : ((2 * h * k * k + 1 : ℕ) : ℝ) ^ M =
      Real.exp ((M : ℝ) * Real.log ((2 * h * k * k + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_log (pow_pos hDpos M), Real.log_pow]
  rw [← Real.exp_log hNpos, hpow]
  calc
    _ = Real.exp (Real.log (N : ℝ) +
        (M : ℝ) * Real.log ((2 * h * k * k + 1 : ℕ) : ℝ) - p * k / 4) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring_nf
    _ ≤ Real.exp (-p * k / 8) := Real.exp_le_exp.mpr (by linarith)

/-- Fully instantiate the low-light descriptor estimate with the actual
perturbation keys. The only probabilistic variables are the finitely many
keys used by this progression; their two-fold fibers come from the geometric
same-half-line argument. -/
theorem actual_shortPeriod_low_light_runCode_flip_probability_le
    {mesh : AdaptiveMesh} {P e D dilation Ucount k M Ms j h : ℕ}
    {hU : 0 < Ucount} {a d : CyclicGroup (P ^ e) D}
    {beta : (Fin D → Fin Ucount) × (Fin D → mesh.Label)}
    (R : IsHeavyLabelReturn mesh (P ^ e) D dilation Ucount k M hU a d beta j h)
    (hP : P.Prime) (hk : k ≤ P)
    (hunit : Nat.Coprime dilation ((P ^ e) ^ D))
    (hsmall : 2 * (k : ℝ) * mesh.H < 1) (hd : d ≠ 0)
    (hwidth : 1 / (Ucount : ℝ) ≤ mesh.H)
    (hUhalf : 1 / (Ucount : ℝ) ≤ 1 / 2)
    (hySmall : 8 * (M : ℝ) * mesh.H < 1)
    (hbox : 2 * mesh.H * ((k : ℝ) + 1) < 1)
    (color : (Fin D → Fin Ucount) × (Fin D → mesh.Label) → Bool)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hpHalf : p ≤ 1 / 2)
    (hlow : (lightPositions
      (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
        (a + i.val • d)) Ms).card < (k : ℝ) / 2) :
    ∃ code : ColoredRunDescriptions h k Ms,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (runCodeFlipEvent
          (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
            (a + i.val • d))
          (finiteKeyOf (fun i : Fin k => perturbationKey mesh (P ^ e) D dilation
            (a + (i.val : CyclicGroup (P ^ e) D) * d)))
          (heavySupport
            (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
              (a + i.val • d)) Ms)
          code target) ≤ Real.exp (-p * (k : ℝ) / 4) := by
  have hmult := perturbationKey_fin_fiber_card_le_two mesh hP hk hunit hsmall a d hd
  exact shortPeriod_low_light_runCode_flip_probability_le R
    (fun i : Fin k => perturbationKey mesh (P ^ e) D dilation
      (a + (i.val : CyclicGroup (P ^ e) D) * d)) hmult
    (pow_pos hP.pos e) hwidth hUhalf hySmall hbox color target p hp hpHalf hlow

/-- A true geometric heavy-return run code puts every flip assignment that
makes all heavy positions monochromatic into the finite descriptor family. -/
theorem actual_shortPeriod_monochromatic_flip_mem_family
    {mesh : AdaptiveMesh} {P e D dilation Ucount k M Ms j h : ℕ}
    {hU : 0 < Ucount} {a d : CyclicGroup (P ^ e) D}
    {beta : (Fin D → Fin Ucount) × (Fin D → mesh.Label)}
    (R : IsHeavyLabelReturn mesh (P ^ e) D dilation Ucount k M hU a d beta j h)
    (hP : P.Prime)
    (hwidth : 1 / (Ucount : ℝ) ≤ mesh.H)
    (hUhalf : 1 / (Ucount : ℝ) ≤ 1 / 2)
    (hySmall : 8 * (M : ℝ) * mesh.H < 1)
    (hbox : 2 * mesh.H * ((k : ℝ) + 1) < 1)
    (color : (Fin D → Fin Ucount) × (Fin D → mesh.Label) → Bool)
    (target : Bool)
    (ξ : FiniteKeyImage (fun i : Fin k => perturbationKey mesh (P ^ e) D dilation
      (a + (i.val : CyclicGroup (P ^ e) D) * d)) → Bool)
    (hmono : ∀ i, (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
      (a + i.val • d)) i ∈ heavySupport
        (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
          (a + i.val • d)) Ms →
      flipColor (color (literalFullLabel mesh (P ^ e) D dilation Ucount hU
        (a + i.val • d)))
        (ξ (finiteKeyOf (fun i : Fin k => perturbationKey mesh (P ^ e) D dilation
          (a + (i.val : CyclicGroup (P ^ e) D) * d)) i)) = target) :
    ξ ∈ runCodeCoveredFlipFamily (h := h) (k := k) (M := Ms)
      (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
        (a + i.val • d))
      (finiteKeyOf (fun i : Fin k => perturbationKey mesh (P ^ e) D dilation
        (a + (i.val : CyclicGroup (P ^ e) D) * d)))
      (heavySupport (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
        (a + i.val • d)) Ms) target := by
  let word : Fin k → (Fin D → Fin Ucount) × (Fin D → mesh.Label) :=
    fun i => literalFullLabel mesh (P ^ e) D dilation Ucount hU (a + i.val • d)
  obtain ⟨code, hcode₀⟩ := IsHeavyLabelReturn.shortPeriod_heavyColorCode R
    (pow_pos hP.pos e) hwidth hUhalf hySmall hbox color Ms
  have hcode : ∀ i b, HasRunColor code i b ↔
      word i ∈ heavySupport word Ms ∧ color (word i) = b := by
    intro i b
    have h := hcode₀ i b
    simpa [word, mem_heavySupport_iff, wordMultiplicity] using h
  exact runCodeFlipEvent_mem_coveredFamily word
    (finiteKeyOf (fun i : Fin k => perturbationKey mesh (P ^ e) D dilation
      (a + (i.val : CyclicGroup (P ^ e) D) * d)))
    (heavySupport word Ms) code color hcode target ξ (by simpa [word] using hmono)

/-- Avoiding a short event forces a substantial weighted contribution from
both bit classes among the light labels. This is the quantitative output used
by the non-rich flip cover. -/
theorem short_word_light_color_mass_gt {k Ms : ℕ} (word : Fin k → L)
    (ε δ : ℝ) (hεhalf : ε < 1 / 2)
    (ω : L → Bool) (havoid : ω ∉ shortBad word Ms ε) (b : Bool)
    (heligible : δ * k ≤ (lightPositions word Ms).card) :
    (1 / 2 - ε) * (δ * k) <
      ∑ a ∈ (lightSupport word Ms).filter (fun a => ω a = b),
        (wordMultiplicity word a : ℝ) := by
  have hcoeff : 0 ≤ (1 / 2 : ℝ) - ε := by linarith
  have hmass : δ * k ≤
      ∑ a ∈ lightSupport word Ms, (wordMultiplicity word a : ℝ) := by
    rw [light_positions_count]
    exact heligible
  have hbad : ω ∉ weightedBad (lightSupport word Ms)
      (fun a => wordMultiplicity word a) ε := by
    simpa [shortBad] using havoid
  have hcolor := light_weight_color_gt (lightSupport word Ms)
    (fun a => (wordMultiplicity word a : ℝ)) ε ω hbad b
  exact (mul_le_mul_of_nonneg_left hmass hcoeff).trans_lt hcolor

omit [Fintype L] in
/-- The weighted color mass of the light labels is exactly the number of
light positions carrying that bit. -/
theorem light_color_mass_eq_positions {k Ms : ℕ} (word : Fin k → L)
    (ω : L → Bool) (b : Bool) :
    (∑ a ∈ (lightSupport word Ms).filter (fun a => ω a = b),
      (wordMultiplicity word a : ℝ)) =
      ((lightPositions word Ms).filter (fun j => ω (word j) = b)).card := by
  have hnat :
      (∑ a ∈ (lightSupport word Ms).filter (fun a => ω a = b),
        wordMultiplicity word a) =
      (Finset.univ.filter fun j : Fin k =>
        word j ∈ (lightSupport word Ms).filter (fun a => ω a = b)).card := by
    simp only [wordMultiplicity]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
  have hfilter :
      (Finset.univ.filter fun j : Fin k =>
        word j ∈ (lightSupport word Ms).filter (fun a => ω a = b)) =
      (lightPositions word Ms).filter (fun j => ω (word j) = b) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lightPositions]
    constructor
    · rintro ⟨hmem, hcolor⟩
      exact ⟨(Finset.mem_filter.mp hmem).2, hcolor⟩
    · rintro ⟨hlight, hcolor⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hlight⟩, hcolor⟩
  rw [← hfilter]
  exact_mod_cast hnat

/-- A short event's avoidance gives a quantitative lower bound on the number
of light positions in either bit class. This is the non-rich flip-cover input. -/
theorem short_word_light_color_positions_gt {k Ms : ℕ} (word : Fin k → L)
    (ε δ : ℝ) (hεhalf : ε < 1 / 2)
    (ω : L → Bool) (havoid : ω ∉ shortBad word Ms ε) (b : Bool)
    (heligible : δ * k ≤ (lightPositions word Ms).card) :
    (1 / 2 - ε) * (δ * k) <
      ((lightPositions word Ms).filter (fun j => ω (word j) = b)).card := by
  rw [← light_color_mass_eq_positions word ω b]
  exact short_word_light_color_mass_gt word ε δ hεhalf ω havoid b heligible

/-- At the source threshold of half the positions being light, avoidance of
the short event makes the entire word rich in both colors. This feeds the
rich-or-heavy dichotomy for the baseline two-color construction. -/
theorem short_word_avoiding_implies_rich {k Ms : ℕ} (word : Fin k → L)
    (ω : L → Bool) (havoid : ω ∉ shortBad word Ms (1 / 3355443200 : ℝ))
    (heligible : (1 / 2 : ℝ) * k ≤ (lightPositions word Ms).card) :
    ∀ b, k ≤ 100 * (Finset.univ.filter fun j : Fin k => ω (word j) = b).card := by
  intro b
  have hlight := short_word_light_color_positions_gt word (1 / 3355443200 : ℝ) (1 / 2 : ℝ)
    (by norm_num) ω havoid b heligible
  let J := (lightPositions word Ms).filter (fun j => ω (word j) = b)
  have hsub : J ⊆ Finset.univ.filter (fun j : Fin k => ω (word j) = b) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  have hcard := Finset.card_le_card hsub
  have hreal : (k : ℝ) ≤ 100 * ((Finset.univ.filter
      (fun j : Fin k => ω (word j) = b)).card : ℝ) := by
    have hlight' : (99 / 400 : ℝ) * k < (J.card : ℝ) := by
      change (99 / 400 : ℝ) * k <
        ((lightPositions word Ms).filter (fun j => ω (word j) = b)).card
      nlinarith [hlight]
    have hcard' : (J.card : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin k => ω (word j) = b)).card : ℝ) := by
      exact_mod_cast hcard
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hc0 : (0 : ℝ) ≤
        ((Finset.univ.filter (fun j : Fin k => ω (word j) = b)).card : ℝ) := by positivity
    nlinarith
  exact_mod_cast hreal

/-- If every literal key occurs in at most two positions, the light
positions of either bit class force at least half as many distinct keys. This
is the high-light-mass input to the non-rich sparse-flip estimate. -/
theorem short_word_light_color_keys_gt {Key : Type*} [DecidableEq Key]
    {k Ms : ℕ} (word : Fin k → L) (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun j => key j = a).card ≤ 2)
    (ε δ : ℝ) (hεhalf : ε < 1 / 2)
    (ω : L → Bool) (havoid : ω ∉ shortBad word Ms ε) (b : Bool)
    (heligible : δ * k ≤ (lightPositions word Ms).card) :
    ((1 / 2 - ε) * (δ * k) / 2) <
      (((lightPositions word Ms).filter (fun j => ω (word j) = b)).image key).card := by
  let J := (lightPositions word Ms).filter (fun j => ω (word j) = b)
  have hpos := short_word_light_color_positions_gt word ε δ hεhalf ω havoid b heligible
  have hcard : J.card ≤ 2 * (J.image key).card :=
    card_le_two_mul_keys key hmult J
  have hcardR : (J.card : ℝ) ≤ 2 * (J.image key).card := by
    exact_mod_cast hcard
  have hpos' : (1 / 2 - ε) * (δ * k) < (J.card : ℝ) := by
    simpa [J] using hpos
  change (1 / 2 - ε) * (δ * k) / 2 < (J.image key).card
  linarith

/-- The third-family balance event forces linearly many distinct light keys
opposite any proposed target color. Such keys must all be flipped in the
literal-key perturbation event for the same progression. -/
theorem high_light_target_event_bound {Key : Type*} [Fintype Key] [DecidableEq Key]
    {k Ms : ℕ} (word : Fin k → L) (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun j => key j = a).card ≤ 2)
    (ω : L → Bool)
    (havoid : ω ∉ shortBad word Ms (1 / 3355443200 : ℝ))
    (heligible : (1 / 2 : ℝ) * k ≤ (lightPositions word Ms).card)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    let σ : _root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.Signature Key k :=
      fun i => (ω (word i), key i)
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.targetEvent σ target) ≤
      p ^ (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys σ target).card ∧
    (99 / 800 : ℝ) * k <
      ((_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys σ target).card : ℝ) := by
  classical
  dsimp
  let σ : _root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.Signature Key k :=
    fun i => (ω (word i), key i)
  have hprob := _root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.target_probability_le_flip_pow
    hp hp1 σ target
  let J := (lightPositions word Ms).filter (fun i => ω (word i) = !target)
  have hmany := short_word_light_color_keys_gt word key hmult
    (1 / 3355443200 : ℝ) (1 / 2 : ℝ) (by norm_num) ω havoid
    (b := Bool.not target) (heligible := heligible)
  have hsub : J.image key ⊆
      _root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys σ target := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    change key i ∈ (Finset.univ.filter fun j => (σ j).1 ≠ target).image
      (fun j => (σ j).2)
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    change ω (word i) ≠ target
    have hcolor := (Finset.mem_filter.mp hi).2
    rw [hcolor]
    cases target <;> decide
  have hcard := Finset.card_le_card hsub
  have hcardR : ((J.image key).card : ℝ) ≤
      ((_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys σ target).card : ℝ) := by
    exact_mod_cast hcard
  have hmany' : (99 / 800 : ℝ) * k < ((J.image key).card : ℝ) := by
    dsimp [J] at hmany ⊢
    nlinarith [hmany]
  exact ⟨hprob, lt_of_lt_of_le hmany' hcardR⟩

/-- Union-bound the two possible target colors over a finite family of
literal signatures. This is the aggregate high-light estimate once geometry
has bounded the number of distinct signatures and the opposite-key support. -/
theorem high_light_signature_family_probability_le
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k C : ℕ}
    (signatures : Finset
      (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.Signature Key k))
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hsupport : ∀ σ ∈ signatures, ∀ b,
      C ≤ (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys σ b).card) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      ((signatures.product Finset.univ).biUnion fun sb =>
        _root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.targetEvent sb.1 sb.2) ≤
      2 * (signatures.card : ℝ) * p ^ C := by
  classical
  let indices : Finset
      (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.Signature Key k × Bool) :=
    signatures.product Finset.univ
  let events := fun sb :
      _root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.Signature Key k × Bool =>
    _root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.targetEvent sb.1 sb.2
  change FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
    (indices.biUnion events) ≤ _
  have hunion := FiniteProbability.prob_biUnion_le
    (FiniteProbability.bernoulliWeight_nonneg hp hp1) indices events
  have hterms : ∀ sb ∈ indices,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p) (events sb) ≤ p ^ C := by
    intro sb hsb
    obtain ⟨σ, b⟩ := sb
    have hsig : σ ∈ signatures := by simpa [indices] using hsb
    have hprob := _root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.target_probability_le_flip_pow
      hp hp1 σ b
    have hnat : C ≤
        (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys σ b).card :=
      hsupport σ hsig b
    exact hprob.trans (pow_le_pow_of_le_one hp hp1 hnat)
  have hsum : (∑ sb ∈ indices,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p) (events sb)) ≤
      (indices.card : ℝ) * p ^ C := by
    calc
      _ ≤ ∑ _sb ∈ indices, p ^ C := Finset.sum_le_sum fun sb hsb => hterms sb hsb
      _ = _ := by simp
  have hcard : (indices.card : ℝ) = 2 * (signatures.card : ℝ) := by
    simp [indices, Finset.card_product]
    ring
  calc
    _ ≤ ∑ sb ∈ indices,
        FiniteProbability.prob (FiniteProbability.bernoulliWeight p) (events sb) := hunion
    _ ≤ (indices.card : ℝ) * p ^ C := hsum
    _ = 2 * (signatures.card : ℝ) * p ^ C := by rw [hcard]

/-- Convert the high-light distinct-key estimate to an integral exponent
usable directly in a finite signature union. -/
theorem high_light_target_oppositeKeys_card_ge_div_nine
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k Ms : ℕ}
    (word : Fin k → L) (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter fun j => key j = a).card ≤ 2)
    (ω : L → Bool) (havoid : ω ∉ shortBad word Ms (1 / 3355443200 : ℝ))
    (heligible : (1 / 2 : ℝ) * k ≤ (lightPositions word Ms).card)
    (target : Bool) :
    k / 9 ≤ (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys
      (fun i => (ω (word i), key i)) target).card := by
  have hbound := high_light_target_event_bound word key hmult ω havoid heligible
    target (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hmul : (k : ℝ) ≤ 9 *
      ((_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys
        (fun i => (ω (word i), key i)) target).card : ℝ) := by
    nlinarith [hbound.2]
  have hnat : k ≤ 9 *
      (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys
        (fun i => (ω (word i), key i)) target).card := by
    exact_mod_cast hmul
  omega

/-- The high-light target estimate for the actual cyclic construction. This
instantiates the generic flip bound with the true affine-progression keys and
the proved same-half-line multiplicity-two theorem. -/
theorem actual_high_light_target_event_bound
    {mesh : AdaptiveMesh} {P e D dilation Ucount k Ms : ℕ} {hU : 0 < Ucount}
    (hP : P.Prime) (hk : k ≤ P)
    (hunit : Nat.Coprime dilation ((P ^ e) ^ D))
    (hsmall : 2 * (k : ℝ) * mesh.H < 1)
    (a d : CyclicGroup (P ^ e) D) (hd : d ≠ 0)
    (ω : FullLabel D (Fin Ucount) mesh.Label → Bool)
    (havoid : ω ∉ shortBad
      (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
        (a + i.val • d)) Ms (1 / 3355443200 : ℝ))
    (heligible : (1 / 2 : ℝ) * k ≤
      (lightPositions
        (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
          (a + i.val • d)) Ms).card)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    let key : Fin k → (Fin D → mesh.Label) × ℤ :=
      fun i => perturbationKey mesh (P ^ e) D dilation
        (a + (i.val : CyclicGroup (P ^ e) D) * d)
    let σ : _root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.Signature
        (FiniteKeyImage key) k := fun i => (ω
          (literalFullLabel mesh (P ^ e) D dilation Ucount hU (a + i.val • d)),
          finiteKeyOf key i)
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.targetEvent σ target) ≤
      p ^ (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys σ target).card ∧
    (99 / 800 : ℝ) * k <
      ((_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys σ target).card : ℝ) := by
  classical
  dsimp
  let word : Fin k → FullLabel D (Fin Ucount) mesh.Label := fun i =>
    literalFullLabel mesh (P ^ e) D dilation Ucount hU (a + i.val • d)
  let key : Fin k → (Fin D → mesh.Label) × ℤ := fun i =>
    perturbationKey mesh (P ^ e) D dilation
      (a + (i.val : CyclicGroup (P ^ e) D) * d)
  have hmult := perturbationKey_fin_fiber_card_le_two
    mesh hP hk hunit hsmall a d hd
  have hfiniteMult := finiteKeyOf_fiber_card_le_two key hmult
  exact high_light_target_event_bound word (finiteKeyOf key) hfiniteMult
    ω havoid heligible target p hp hp1

/-- The contribution of a short-period event with at least `δ k` light positions. -/
theorem shortBad_tail {k M : ℕ} (word : Fin k → L) (hk : 0 < k) (hM : 0 < M)
    (ε δ : ℝ) (hε : 0 ≤ ε) (heligible : δ * k ≤
      ∑ b ∈ lightSupport word M, (wordMultiplicity word b : ℝ)) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2)) (shortBad word M ε) ≤
      2 * Real.exp (-(2 * ε ^ 2 * δ * M)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  refine (weightedBad_tail (lightSupport word M) (fun b => wordMultiplicity word b)
    ε ((k : ℝ) / M) hε (div_pos hkR hMR) ?_).trans ?_
  · intro b hb
    refine ⟨by positivity, (le_div_iff₀ hMR).2 ?_⟩
    have hb' := (Finset.mem_filter.mp hb).2
    exact_mod_cast (by simpa only [Nat.mul_comm] using hb' : wordMultiplicity word b * M ≤ k)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have h := mul_le_mul_of_nonneg_left heligible (show 0 ≤ 2 * ε ^ 2 by positivity)
    apply (le_div_iff₀ (div_pos hkR hMR)).2
    have heq : 2 * ε ^ 2 * δ * M * ((k : ℝ) / M) = (2 * ε ^ 2) * (δ * k) := by
      field_simp [ne_of_gt hMR]
    rw [heq]
    exact h

/-- Avoiding a finite collection of events determined by their indicated labels.
This permits heterogeneous events, in particular weighted short tests alongside
the two existing families. Independence is proved from the supports. -/
theorem fair_exists_of_support_margins {I : Type*} [Fintype I] [DecidableEq I]
    (support : I → Finset L) (bad : I → Finset (L → Bool)) (z : I → ℝ)
    (hdep : ∀ i, FiniteProbability.DependsOn (support i) (bad i))
    (hz : ∀ i, 0 < z i) (hzhalf : ∀ i, z i ≤ 1 / 2)
    (B : ℝ) (hincident : ∀ b, ∑ j ∈ Finset.univ.filter (fun j => b ∈ support j), z j ≤ B)
    (hmargin : ∀ i, FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2)) (bad i) ≤
      z i * Real.exp (-2 * ((support i).card * B))) :
    ∃ ω, ∀ i, ω ∉ bad i := by
  classical
  let w : (L → Bool) → ℝ := FiniteProbability.bernoulliWeight (1 / 2)
  let P := FiniteLocalLemma.Probability.ofWeights w
    (FiniteProbability.bernoulliWeight_nonneg (by norm_num) (by norm_num))
    (FiniteProbability.sum_bernoulliWeight _)
  refine FiniteLocalLemma.exists_avoiding P bad (outerNeighbors support) z hz
    (fun i => (hzhalf i).trans_lt (by norm_num)) ?_ ?_
  · intro i T hiT hTN
    apply FiniteProbability.prob_inter_of_disjoint_supports (1 / 2)
      (bad i) (FiniteLocalLemma.avoid bad T) (support i) (T.biUnion support) (hdep i)
    · intro ω η hagree
      simp only [FiniteLocalLemma.mem_avoid]
      have he (j : I) (hj : j ∈ T) := hdep j ω η
        (fun b hb => hagree b (Finset.mem_biUnion.mpr ⟨j, hj, hb⟩))
      exact ⟨fun h j hj hjη => h j hj ((he j hj).mpr hjη),
        fun h j hj hjω => h j hj ((he j hj).mp hjω)⟩
    · exact outer_nonneighbor_supports_disjoint support i T hiT hTN
  · intro i
    have hn := outer_neighbor_weight_bound support z (fun j => (hz j).le) B hincident i
    refine (hmargin i).trans (mul_le_mul_of_nonneg_left ?_ (hz i).le)
    calc
      _ ≤ Real.exp (-2 * ∑ j ∈ outerNeighbors support i, z j) := by
        exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := outer_exp_sum_le_product _ _ (fun j _ => (hz j).le) (fun j _ => hzhalf j)

/-- Scalar margin for an ordinary quarter-balancing event when the total
incident weight from all event families is at most `1/500`. -/
theorem fair_balancing_margin_of_incident_budget {n : ℕ} (hn : 100 ≤ n)
    {B : ℝ} (hB : B ≤ 1 / 500) :
    2 * Real.exp (-((n : ℝ) / 8)) ≤
      Real.exp (-((n : ℝ) / 32)) * Real.exp (-2 * (n : ℝ) * B) := by
  have hc : (1 / 32 : ℝ) + 2 * B ≤ 1 / 32 + 1 / 250 := by linarith
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 2 ≤ Real.exp ((1 / 8 - (1 / 32 + 1 / 250)) * (n : ℝ)) := by
    have hexp := Real.add_one_le_exp ((1 / 8 - (1 / 32 + 1 / 250)) * (n : ℝ))
    norm_num at hexp ⊢
    nlinarith [hexp, hnR]
  calc
    2 * Real.exp (-((n : ℝ) / 8)) ≤
        Real.exp ((1 / 8 - (1 / 32 + 1 / 250)) * (n : ℝ)) *
          Real.exp (-((n : ℝ) / 8)) :=
      mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (-((1 / 32 + 1 / 250) * (n : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-((n : ℝ) / 32)) * Real.exp (-2 * (n : ℝ) * B) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hc]

/-- A fair-balance family and a second, arbitrary support-local event family
can be avoided by one coloring. The local lemma sees both families in a
single disjoint-support graph; separate incident-weight budgets are summed
before either event's probability margin is checked. -/
theorem fair_and_second_family_exists {G I : Type*}
    [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    (gsupport : G → Finset L) (isupport : I → Finset L)
    (ibad : I → Finset (L → Bool)) (iz : I → ℝ)
    (ihdep : ∀ i, FiniteProbability.DependsOn (isupport i) (ibad i))
    (hGsize : ∀ i, (100 : ℝ) ≤ (gsupport i).card)
    {BG BI B : ℝ}
    (hGincident : ∀ b,
      ∑ i ∈ Finset.univ.filter (fun i => b ∈ gsupport i),
        Real.exp (-((gsupport i).card : ℝ) / 32) ≤ BG)
    (hIincident : ∀ b,
      ∑ i ∈ Finset.univ.filter (fun i => b ∈ isupport i), iz i ≤ BI)
    (hbudget : BG + BI ≤ B) (hB : B ≤ 1 / 500)
    (hiz : ∀ i, 0 < iz i) (hizhalf : ∀ i, iz i ≤ 1 / 2)
    (ihmargin : ∀ i,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2)) (ibad i) ≤
        iz i * Real.exp (-2 * ((isupport i).card * B))) :
    ∃ ω : L → Bool,
      (∀ i b, (gsupport i).card ≤
        4 * ((gsupport i).filter (fun a => ω a = b)).card) ∧
      (∀ i, ω ∉ ibad i) := by
  classical
  let support : G ⊕ I → Finset L := Sum.elim gsupport isupport
  let bad : G ⊕ I → Finset (L → Bool) :=
    Sum.elim (fun i => fairBalancingBad (gsupport i)) ibad
  let z : G ⊕ I → ℝ := Sum.elim
    (fun i => Real.exp (-((gsupport i).card : ℝ) / 32)) iz
  have hdep : ∀ i, FiniteProbability.DependsOn (support i) (bad i) := by
    intro i
    cases i with
    | inl i => exact fairBalancingBad_depends (gsupport i)
    | inr i => exact ihdep i
  have hz : ∀ i, 0 < z i := by
    intro i
    cases i with
    | inl i => exact Real.exp_pos _
    | inr i => exact hiz i
  have hzhalf : ∀ i, z i ≤ 1 / 2 := by
    intro i
    cases i with
    | inl i => exact (outer_weight_lt_half (hGsize i)).le
    | inr i => exact hizhalf i
  have hincident : ∀ b,
      ∑ j ∈ Finset.univ.filter (fun j => b ∈ support j), z j ≤ B := by
    intro b
    have hsplit :
        (∑ j ∈ Finset.univ.filter (fun j => b ∈ support j), z j) =
          (∑ i ∈ Finset.univ.filter (fun i => b ∈ gsupport i),
            Real.exp (-((gsupport i).card : ℝ) / 32)) +
          (∑ i ∈ Finset.univ.filter (fun i => b ∈ isupport i), iz i) := by
      classical
      simp [support, z, Finset.sum_filter, Fintype.sum_sum_type]
      rfl
    rw [hsplit]
    exact (add_le_add (hGincident b) (hIincident b)).trans hbudget
  have hmargin : ∀ i,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2)) (bad i) ≤
        z i * Real.exp (-2 * ((support i).card * B)) := by
    intro i
    cases i with
    | inl i =>
        change FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2))
          (fairBalancingBad (gsupport i)) ≤ _
        have htail := fair_balancing_tail (gsupport i)
        have hscalar := fair_balancing_margin_of_incident_budget
          (n := (gsupport i).card) (by exact_mod_cast hGsize i) hB
        have hscalar' : 2 * Real.exp (-((gsupport i).card : ℝ) / 8) ≤
            Real.exp (-((gsupport i).card : ℝ) / 32) *
              Real.exp (-2 * (((gsupport i).card : ℝ) * B)) := by
          convert hscalar using 1 <;> congr 1 <;> ring_nf
        change FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2))
          (fairBalancingBad (gsupport i)) ≤
            Real.exp (-((gsupport i).card : ℝ) / 32) *
              Real.exp (-2 * (((gsupport i).card : ℝ) * B))
        exact htail.trans hscalar'
    | inr i =>
        simpa [support, bad, z] using ihmargin i
  obtain ⟨ω, hω⟩ := fair_exists_of_support_margins support bad z hdep hz hzhalf B
    hincident hmargin
  refine ⟨ω, ?_, ?_⟩
  · intro i b
    exact (not_mem_fairBalancingBad_iff (gsupport i) ω).mp (hω (Sum.inl i)) b
  · intro i
    exact hω (Sum.inr i)

omit [Fintype L] in
/-- Explicit incidence-to-neighbor estimate for short events. If at most `T`
short words in the indexed family contain a given label, and each weight is at
most `z`, then any event supported on `l` labels pays at most `l * T * z`
in incident short-event weight. This count includes multiple intersections
without an independence assumption on overlapping events. -/
theorem short_incident_weight {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (word : I → Fin k → L) (M T : ℕ) (weight : I → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (hw : ∀ i, weight i ≤ z)
    (hcount : ∀ b, (Finset.univ.filter fun i => b ∈ Finset.univ.image (word i)).card ≤ T)
    (b : L) :
    ∑ i ∈ Finset.univ.filter (fun i => b ∈ lightSupport (word i) M), weight i ≤ T * z := by
  classical
  have hsub : (Finset.univ.filter fun i => b ∈ lightSupport (word i) M) ⊆
      (Finset.univ.filter fun i => b ∈ Finset.univ.image (word i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (Finset.mem_filter.mp hi).1
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => b ∈ lightSupport (word i) M), z :=
      Finset.sum_le_sum (fun i _ => hw i)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans (hcount b)) hz

/-- Incidence bound for an injectively indexed family of actual short-period
words: the geometric word-cover cardinality supplies the hypothesis needed by
the weighted event estimate. -/
theorem actual_short_incident_weight {I : Type*} [Fintype I] [DecidableEq I]
    {mesh : AdaptiveMesh} {n M Ms D k h₀ : ℕ} {hn : 0 < n}
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label) (hinj : Function.Injective word)
    (hword : ∀ i, ∃ (q lam j p : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label), 0 < q ∧ p ≤ h₀ ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p) ∧
      word i = fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d))
    (weight : I → ℝ) (z : ℝ) (hz : 0 ≤ z) (hw : ∀ i, weight i ≤ z)
    (β : FullLabel D (Fin n) mesh.Label) :
    ∑ i ∈ Finset.univ.filter (fun i => β ∈ lightSupport (word i) Ms), weight i ≤
      (((h₀ + 1) * h₀ ^ D * k *
        OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) * z := by
  apply short_incident_weight word Ms
    ((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D))
    weight z hz hw ?_ β
  intro b
  exact OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.short_word_incidence
    word hinj hword b

/-- Apply the asymmetric local lemma to a concrete injectively indexed
family of actual short-period words. This packages the third event family
(including the weighted-tail estimate and the geometric label-incidence
count); the caller supplies the final scalar local-lemma margins needed to
combine it with other event families. -/
theorem actual_short_family_avoids
    {I : Type*} [Fintype I] [DecidableEq I]
    {mesh : AdaptiveMesh} {n M Ms D k h₀ : ℕ} {hn : 0 < n}
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label)
    (hinj : Function.Injective word)
    (hword : ∀ i, ∃ (q lam j p : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label), 0 < q ∧ p ≤ h₀ ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p) ∧
      word i = fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d))
    (hMs : 0 < Ms) (hk : 0 < k) (ε δ z B : ℝ)
    (hε : 0 ≤ ε) (hz : 0 < z) (hzhalf : z ≤ 1 / 2)
    (hlight : ∀ i, δ * k ≤ (lightPositions (word i) Ms).card)
    (hinc : (((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) * z ≤ B)
    (hprob : ∀ i, 2 * Real.exp (-(2 * ε ^ 2 * δ * Ms)) ≤
      z * Real.exp (-2 * ((lightSupport (word i) Ms).card * B))) :
    ∃ ω : FullLabel D (Fin n) mesh.Label → Bool,
      ∀ i, ω ∉ shortBad (word i) Ms ε := by
  classical
  let support : I → Finset (FullLabel D (Fin n) mesh.Label) :=
    fun i => lightSupport (word i) Ms
  let bad : I → Finset (FullLabel D (Fin n) mesh.Label → Bool) :=
    fun i => shortBad (word i) Ms ε
  have hincident : ∀ β : FullLabel D (Fin n) mesh.Label,
      ∑ i ∈ Finset.univ.filter (fun i => β ∈ support i), z ≤ B := by
    intro β
    have h := actual_short_incident_weight (Ms := Ms) word hinj hword (fun _ => z) z hz.le
      (fun _ => le_rfl) β
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => β ∈ lightSupport (word i) Ms), z := by
        rfl
      _ ≤ (((h₀ + 1) * h₀ ^ D * k *
        OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) * z := h
      _ ≤ B := hinc
  refine fair_exists_of_support_margins support bad (fun _ => z) ?_ ?_ ?_ B hincident ?_
  · intro i
    exact weightedBad_depends _ _ _
  · exact fun _ => hz
  · exact fun _ => hzhalf
  · intro i
    have hmass : δ * k ≤
        ∑ b ∈ lightSupport (word i) Ms, (wordMultiplicity (word i) b : ℝ) := by
      have hi := hlight i
      rw [← light_positions_count] at hi
      exact hi
    have htail := shortBad_tail (word i) hk hMs ε δ hε hmass
    exact htail.trans (hprob i)

/-- A scalar exponential margin suffices for the concrete third-family LLL
application. The local probability condition is derived uniformly from the
light-support size bound, rather than supplied separately for every word. -/
theorem actual_short_family_avoids_of_exponential_margin
    {I : Type*} [Fintype I] [DecidableEq I]
    {mesh : AdaptiveMesh} {n M Ms D k h₀ : ℕ} {hn : 0 < n}
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label)
    (hinj : Function.Injective word)
    (hword : ∀ i, ∃ (q lam j p : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label), 0 < q ∧ p ≤ h₀ ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p) ∧
      word i = fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d))
    (hMs : 0 < Ms) (hk : 0 < k) (ε δ B : ℝ)
    (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hlight : ∀ i, δ * k ≤ (lightPositions (word i) Ms).card)
    (hinc : (((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) *
        Real.exp (-(ε ^ 2 * δ * Ms)) ≤ B)
    (hmargin : 2 ≤ Real.exp (ε ^ 2 * δ * Ms - 2 * k * B)) :
    ∃ ω : FullLabel D (Fin n) mesh.Label → Bool,
      ∀ i, ω ∉ shortBad (word i) Ms ε := by
  have htwoA : 2 ≤ Real.exp (ε ^ 2 * δ * Ms) := by
    have hle : ε ^ 2 * δ * Ms - 2 * k * B ≤ ε ^ 2 * δ * Ms := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hprod : 0 ≤ 2 * k * B :=
        mul_nonneg (mul_nonneg (by norm_num) hk0) hB
      linarith
    exact hmargin.trans (Real.exp_le_exp.mpr hle)
  have hz : 0 < Real.exp (-(ε ^ 2 * δ * Ms)) := Real.exp_pos _
  have hzhalf : Real.exp (-(ε ^ 2 * δ * Ms)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num) htwoA
  have hprob : ∀ i, 2 * Real.exp (-(2 * ε ^ 2 * δ * Ms)) ≤
      Real.exp (-(ε ^ 2 * δ * Ms)) *
        Real.exp (-2 * ((lightSupport (word i) Ms).card * B)) := by
    intro i
    have hcard : ((lightSupport (word i) Ms).card : ℝ) ≤ k := by
      exact_mod_cast lightSupport_card_le (word i) Ms
    have harg : ε ^ 2 * δ * Ms - 2 * k * B ≤
        ε ^ 2 * δ * Ms - 2 * (lightSupport (word i) Ms).card * B := by
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (mul_nonneg (sub_nonneg.mpr hcard) hB)]
    have htwo : 2 ≤ Real.exp (ε ^ 2 * δ * Ms -
        2 * (lightSupport (word i) Ms).card * B) :=
      hmargin.trans (Real.exp_le_exp.mpr harg)
    calc
      _ ≤ Real.exp (ε ^ 2 * δ * Ms - 2 * (lightSupport (word i) Ms).card * B) *
          Real.exp (-(2 * ε ^ 2 * δ * Ms)) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := by
        calc
          Real.exp (ε ^ 2 * δ * Ms - 2 * (lightSupport (word i) Ms).card * B) *
              Real.exp (-(2 * ε ^ 2 * δ * Ms)) =
              Real.exp (ε ^ 2 * δ * Ms - 2 * (lightSupport (word i) Ms).card * B +
                -(2 * ε ^ 2 * δ * Ms)) := (Real.exp_add _ _).symm
          _ = Real.exp (-(ε ^ 2 * δ * Ms) - 2 * (lightSupport (word i) Ms).card * B) := by
            congr 1
            ring
          _ = Real.exp (-(ε ^ 2 * δ * Ms) +
              -2 * ((lightSupport (word i) Ms).card * B)) := by
            congr 1
            ring
          _ = Real.exp (-(ε ^ 2 * δ * Ms)) *
              Real.exp (-2 * ((lightSupport (word i) Ms).card * B)) := Real.exp_add _ _
  apply actual_short_family_avoids word hinj hword hMs hk ε δ
    (Real.exp (-(ε ^ 2 * δ * Ms))) B hε hz hzhalf hlight hinc hprob

/-- Simultaneously balance a family of ordinary supports and avoid the
concrete run-coded short-period events. This is the actual third-family event
construction in the same LLL as the balancing supports: the geometric word
incidence gives its contribution to the shared budget, and the weighted-tail
bound supplies its local margin. -/
theorem actual_short_family_with_balancing
    {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    {mesh : AdaptiveMesh} {n M Ms D k h₀ : ℕ} {hn : 0 < n}
    (gsupport : G → Finset (FullLabel D (Fin n) mesh.Label))
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label)
    (hinj : Function.Injective word)
    (hword : ∀ i, ∃ (q lam j p : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label), 0 < q ∧ p ≤ h₀ ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p) ∧
      word i = fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d))
    (ε δ BG BI B : ℝ) (hε : 0 ≤ ε) (hB0 : 0 ≤ B) (hB : B ≤ 1 / 500)
    (hGsize : ∀ i, (100 : ℝ) ≤ (gsupport i).card)
    (hGincident : ∀ β,
      ∑ i ∈ Finset.univ.filter (fun i => β ∈ gsupport i),
        Real.exp (-((gsupport i).card : ℝ) / 32) ≤ BG)
    (hbudget : BG + BI ≤ B)
    (hMs : 0 < Ms) (hk : 0 < k)
    (hlight : ∀ i, δ * k ≤ (lightPositions (word i) Ms).card)
    (hinc : (((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) *
        Real.exp (-(ε ^ 2 * δ * Ms)) ≤ BI)
    (hmargin : 2 ≤ Real.exp (ε ^ 2 * δ * Ms - 2 * k * B)) :
    ∃ ω : FullLabel D (Fin n) mesh.Label → Bool,
      (∀ i b, (gsupport i).card ≤
        4 * ((gsupport i).filter (fun β => ω β = b)).card) ∧
      (∀ i, ω ∉ shortBad (word i) Ms ε) := by
  classical
  let z₀ : ℝ := Real.exp (-(ε ^ 2 * δ * Ms))
  let ssupport : I → Finset (FullLabel D (Fin n) mesh.Label) :=
    fun i => lightSupport (word i) Ms
  let sbad : I → Finset (FullLabel D (Fin n) mesh.Label → Bool) :=
    fun i => shortBad (word i) Ms ε
  have hz : 0 < z₀ := Real.exp_pos _
  have htwoA : 2 ≤ Real.exp (ε ^ 2 * δ * Ms) := by
    have hle : ε ^ 2 * δ * Ms - 2 * k * B ≤ ε ^ 2 * δ * Ms := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hprod : 0 ≤ 2 * k * B :=
        mul_nonneg (mul_nonneg (by norm_num) hk0) hB0
      linarith
    exact hmargin.trans (Real.exp_le_exp.mpr hle)
  have hzhalf : z₀ ≤ 1 / 2 := by
    dsimp [z₀]
    rw [Real.exp_neg]
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num) htwoA
  have hIincident : ∀ β,
      ∑ i ∈ Finset.univ.filter (fun i => β ∈ ssupport i), z₀ ≤ BI := by
    intro β
    have hgeom := actual_short_incident_weight (Ms := Ms) word hinj hword
      (fun _ => z₀) z₀ hz.le (fun _ => le_rfl) β
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => β ∈ lightSupport (word i) Ms), z₀ := rfl
      _ ≤ (((h₀ + 1) * h₀ ^ D * k *
        OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) * z₀ := hgeom
      _ ≤ BI := by simpa [z₀] using hinc
  have hmargin' : ∀ i,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2)) (sbad i) ≤
        z₀ * Real.exp (-2 * ((ssupport i).card * B)) := by
    intro i
    have hmass : δ * k ≤
        ∑ β ∈ lightSupport (word i) Ms, (wordMultiplicity (word i) β : ℝ) := by
      have hi := hlight i
      rw [← light_positions_count] at hi
      exact hi
    have htail := shortBad_tail (word i) hk hMs ε δ hε hmass
    have hcard : ((lightSupport (word i) Ms).card : ℝ) ≤ k := by
      exact_mod_cast lightSupport_card_le (word i) Ms
    have harg : ε ^ 2 * δ * Ms - 2 * k * B ≤
        ε ^ 2 * δ * Ms - 2 * (lightSupport (word i) Ms).card * B := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
        (mul_nonneg (sub_nonneg.mpr hcard) hB0)]
    have htwo : 2 ≤ Real.exp (ε ^ 2 * δ * Ms -
        2 * (lightSupport (word i) Ms).card * B) :=
      hmargin.trans (Real.exp_le_exp.mpr harg)
    have hprob : 2 * Real.exp (-(2 * ε ^ 2 * δ * Ms)) ≤
        z₀ * Real.exp (-2 * ((lightSupport (word i) Ms).card * B)) := by
      calc
        _ ≤ Real.exp (ε ^ 2 * δ * Ms - 2 * (lightSupport (word i) Ms).card * B) *
            Real.exp (-(2 * ε ^ 2 * δ * Ms)) :=
          mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
        _ = z₀ * Real.exp (-2 * ((lightSupport (word i) Ms).card * B)) := by
          dsimp [z₀]
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring_nf
    exact htail.trans hprob
  have hdep : ∀ i, FiniteProbability.DependsOn (ssupport i) (sbad i) := by
    intro i
    exact weightedBad_depends _ _ _
  obtain ⟨ω, hω⟩ := fair_and_second_family_exists gsupport ssupport sbad
    (fun _ => z₀) hdep hGsize hGincident hIincident hbudget hB
    (fun _ => hz) (fun _ => hzhalf) hmargin'
  refine ⟨ω, hω.1, ?_⟩
  intro i
  exact hω.2 i

/-- Semantic index predicate for the entire family of realized short-period
words, rather than an arbitrary subfamily. -/
def IsActualShortWord (mesh : AdaptiveMesh) {n M D k h₀ : ℕ} {hn : 0 < n}
    (w : Fin k → FullLabel D (Fin n) mesh.Label) : Prop :=
  ∃ (q lam j p : ℕ) (a d : CyclicGroup q D)
    (βheavy : FullLabel D (Fin n) mesh.Label),
      0 < q ∧ p ≤ h₀ ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p) ∧
      w = fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d)

/-- The event-eligible members of the full realized short-word family:
short-return words with at least `δ k` light positions. -/
def IsEligibleActualShortWord (mesh : AdaptiveMesh) {n M Ms D k h₀ : ℕ}
    {hn : 0 < n} (δ : ℝ) (w : Fin k → FullLabel D (Fin n) mesh.Label) : Prop :=
  IsActualShortWord mesh (n := n) (M := M) (D := D) (k := k) (h₀ := h₀) (hn := hn) w ∧
    δ * k ≤ (lightPositions w Ms).card

/-- Enlarging the permitted gap parameter preserves a heavy-return witness:
all quantitative displacement bounds only become weaker. -/
theorem IsHeavyLabelReturn.weaken_M
    {mesh : AdaptiveMesh} {q D lam Ucount k M M' : ℕ} {hU : 0 < Ucount}
    {a d : CyclicGroup q D}
    {beta : (Fin D → Fin Ucount) × (Fin D → mesh.Label)} {j h : ℕ}
    (R : IsHeavyLabelReturn mesh q D lam Ucount k M hU a d beta j h)
    (hM : M ≤ M') :
    IsHeavyLabelReturn mesh q D lam Ucount k M' hU a d beta j h := by
  have hk : 0 < k := by have := R.start_lt; omega
  have hMreal : (M : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM
  refine ⟨R.start_lt, R.end_lt, R.gap_pos, ?_, R.start_label, R.end_label,
    R.minimum, R.no_earlier, R.x_card, ?_, R.y_card, ?_, R.dilation_eq⟩
  · have hgap := R.gap_le
    omega
  · intro i
    calc
      |xRep q D (a + (j + h) • d) i - xRep q D (a + j • d) i| ≤
          2 * (M : ℝ) * (1 / (Ucount : ℝ)) / (k : ℝ) := R.x_rate i
      _ = (M : ℝ) * ((2 : ℝ) * (1 / (Ucount : ℝ)) / (k : ℝ)) := by ring
      _ ≤ (M' : ℝ) * ((2 : ℝ) * (1 / (Ucount : ℝ)) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hMreal (by positivity)
      _ = 2 * (M' : ℝ) * (1 / (Ucount : ℝ)) / (k : ℝ) := by ring
  · intro i
    calc
      |yRep q D lam (a + (j + h) • d) i - yRep q D lam (a + j • d) i| ≤
          4 * (M : ℝ) * mesh.H / (k : ℝ) := R.y_rate i
      _ = (M : ℝ) * ((4 : ℝ) * mesh.H / (k : ℝ)) := by ring
      _ ≤ (M' : ℝ) * ((4 : ℝ) * mesh.H / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hMreal (by positivity [mesh.H_pos])
      _ = 4 * (M' : ℝ) * mesh.H / (k : ℝ) := by ring

/-- The unconditional `gap_le` field makes every heavy-return word a member
of the actual-word predicate with period cutoff `2*M`. -/
theorem heavy_return_is_actual_short_word
    {mesh : AdaptiveMesh} {q D lam n k M j p : ℕ} {hn : 0 < n}
    {a d : CyclicGroup q D}
    {β : (Fin D → Fin n) × (Fin D → mesh.Label)}
    (R : IsHeavyLabelReturn mesh q D lam n k M hn a d β j p)
    (hq : 0 < q) :
    IsActualShortWord mesh (n := n) (M := M) (D := D) (k := k)
      (h₀ := 2 * M) (hn := hn)
      (fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d)) := by
  exact ⟨q, lam, j, p, a, d, β, hq, R.gap_le, ⟨R⟩, rfl⟩

/-- The coloring selected by the third-family LLL turns an eligible heavy
return into the fixed-progression high-light flip estimate. This is the
bridge from the event family to actual progression geometry. -/
theorem heavy_return_high_light_target_event_bound
    {mesh : AdaptiveMesh} {P e D dilation Ucount k M Ms j h : ℕ}
    {hU : 0 < Ucount} {a d : CyclicGroup (P ^ e) D}
    {beta : (Fin D → Fin Ucount) × (Fin D → mesh.Label)}
    (R : IsHeavyLabelReturn mesh (P ^ e) D dilation Ucount k M hU a d beta j h)
    (hP : P.Prime) (hk : k ≤ P)
    (hunit : Nat.Coprime dilation ((P ^ e) ^ D))
    (hsmall : 2 * (k : ℝ) * mesh.H < 1) (hd : d ≠ 0)
    (ω : FullLabel D (Fin Ucount) mesh.Label → Bool)
    (havoid : ∀ w : Fin k → FullLabel D (Fin Ucount) mesh.Label,
      IsEligibleActualShortWord mesh (n := Ucount) (M := M) (Ms := Ms)
        (D := D) (k := k) (h₀ := 2 * M) (hn := hU) (1 / 2 : ℝ) w →
        ω ∉ shortBad w Ms (1 / 3355443200 : ℝ))
    (hlight : (1 / 2 : ℝ) * k ≤
      (lightPositions
        (fun i : Fin k => literalFullLabel mesh (P ^ e) D dilation Ucount hU
          (a + i.val • d)) Ms).card)
    (target : Bool) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    let key : Fin k → (Fin D → mesh.Label) × ℤ :=
      fun i => perturbationKey mesh (P ^ e) D dilation
        (a + (i.val : CyclicGroup (P ^ e) D) * d)
    let σ : _root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.Signature
        (FiniteKeyImage key) k := fun i => (ω
          (literalFullLabel mesh (P ^ e) D dilation Ucount hU (a + i.val • d)),
          finiteKeyOf key i)
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.targetEvent σ target) ≤
      p ^ (_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys σ target).card ∧
    (99 / 800 : ℝ) * k <
      ((_root_.OAI.QuantitativeVanDerWaerden.SparsePerturbation.oppositeKeys σ target).card : ℝ) := by
  classical
  let word : Fin k → FullLabel D (Fin Ucount) mesh.Label := fun i =>
    literalFullLabel mesh (P ^ e) D dilation Ucount hU (a + i.val • d)
  have hactual := heavy_return_is_actual_short_word R (pow_pos hP.pos e)
  have heligible : IsEligibleActualShortWord mesh (n := Ucount) (M := M) (Ms := Ms)
      (D := D) (k := k) (h₀ := 2 * M) (hn := hU) (1 / 2 : ℝ) word :=
    ⟨hactual, hlight⟩
  have havoid' := havoid word heligible
  exact actual_high_light_target_event_bound hP hk hunit hsmall a d hd ω havoid'
    hlight target p hp hp1

/-- The selected outer coloring makes every eligible short word rich: the
third LLL family rules out the short event, and the half-light threshold
then supplies the baseline rich-or-heavy dichotomy's rich conclusion. -/
theorem eligible_short_words_are_rich
    {mesh : AdaptiveMesh} {n M Ms D k h₀ : ℕ} {hn : 0 < n}
    (ω : FullLabel D (Fin n) mesh.Label → Bool)
    (havoid : ∀ w : Fin k → FullLabel D (Fin n) mesh.Label,
      IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms) (D := D)
        (k := k) (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w →
        ω ∉ shortBad w Ms (1 / 3355443200 : ℝ))
    (w : Fin k → FullLabel D (Fin n) mesh.Label)
    (hw : IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms) (D := D)
      (k := k) (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w) :
    ∀ b, k ≤ 100 * (Finset.univ.filter fun j : Fin k => ω (w j) = b).card := by
  exact short_word_avoiding_implies_rich w ω (havoid w hw) hw.2

/-- The exponential-margin form for every realized short word eligible for
the third family. `M` controls the geometric return and incidence bound;
`Ms` is the short multiplicity cutoff used by the weighted events. -/
theorem all_eligible_actual_short_words_avoids_of_exponential_margin
    {mesh : AdaptiveMesh} {n M Ms D k h₀ : ℕ} {hn : 0 < n}
    (hMs : 0 < Ms) (hk : 0 < k) (ε δ B : ℝ)
    (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (hinc : (((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) *
        Real.exp (-(ε ^ 2 * δ * Ms)) ≤ B)
    (hmargin : 2 ≤ Real.exp (ε ^ 2 * δ * Ms - 2 * k * B)) :
    ∃ ω : FullLabel D (Fin n) mesh.Label → Bool,
      ∀ w : Fin k → FullLabel D (Fin n) mesh.Label,
        IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms) (D := D) (k := k)
          (h₀ := h₀) (hn := hn) δ w →
        ω ∉ shortBad w Ms ε := by
  classical
  let I := {w : Fin k → FullLabel D (Fin n) mesh.Label //
    IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms) (D := D) (k := k)
      (h₀ := h₀) (hn := hn) δ w}
  let word : I → Fin k → FullLabel D (Fin n) mesh.Label := Subtype.val
  have hword (i : I) : ∃ (q lam j p : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label), 0 < q ∧ p ≤ h₀ ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p) ∧
      word i = fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d) := i.property.1
  have hlight (i : I) : δ * k ≤ (lightPositions (word i) Ms).card := i.property.2
  obtain ⟨ω, hω⟩ := actual_short_family_avoids_of_exponential_margin
    word Subtype.val_injective hword hMs hk ε δ B hε hB
    hlight hinc hmargin
  refine ⟨ω, fun w hw => ?_⟩
  exact hω ⟨w, hw⟩

/-- The support-level joint LLL applied to the complete finite family of
eligible realized short words. This gives one coloring meeting both ordinary
balancing constraints and every actual short-word event. -/
theorem all_eligible_short_words_with_balancing
    {G : Type*} [Fintype G] [DecidableEq G]
    {mesh : AdaptiveMesh} {n M Ms D k h₀ : ℕ} {hn : 0 < n}
    (gsupport : G → Finset (FullLabel D (Fin n) mesh.Label))
    (ε δ BG BI B : ℝ) (hε : 0 ≤ ε) (hB0 : 0 ≤ B) (hB : B ≤ 1 / 500)
    (hGsize : ∀ i, (100 : ℝ) ≤ (gsupport i).card)
    (hGincident : ∀ β,
      ∑ i ∈ Finset.univ.filter (fun i => β ∈ gsupport i),
        Real.exp (-((gsupport i).card : ℝ) / 32) ≤ BG)
    (hbudget : BG + BI ≤ B)
    (hMs : 0 < Ms) (hk : 0 < k)
    (hinc : (((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) *
        Real.exp (-(ε ^ 2 * δ * Ms)) ≤ BI)
    (hmargin : 2 ≤ Real.exp (ε ^ 2 * δ * Ms - 2 * k * B)) :
    ∃ ω : FullLabel D (Fin n) mesh.Label → Bool,
      (∀ i b, (gsupport i).card ≤
        4 * ((gsupport i).filter (fun β => ω β = b)).card) ∧
      ∀ w : Fin k → FullLabel D (Fin n) mesh.Label,
        IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms) (D := D)
          (k := k) (h₀ := h₀) (hn := hn) δ w →
        ω ∉ shortBad w Ms ε := by
  classical
  let I := {w : Fin k → FullLabel D (Fin n) mesh.Label //
    IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms) (D := D)
      (k := k) (h₀ := h₀) (hn := hn) δ w}
  let word : I → Fin k → FullLabel D (Fin n) mesh.Label := Subtype.val
  have hword (i : I) : ∃ (q lam j p : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label), 0 < q ∧ p ≤ h₀ ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p) ∧
      word i = fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d) :=
    i.property.1
  have hlight (i : I) : δ * k ≤ (lightPositions (word i) Ms).card := i.property.2
  obtain ⟨ω, hω⟩ := actual_short_family_with_balancing gsupport word
    Subtype.val_injective hword ε δ BG BI B hε hB0 hB hGsize hGincident hbudget
    hMs hk hlight hinc hmargin
  refine ⟨ω, hω.1, ?_⟩
  intro w hw
  exact hω.2 ⟨w, hw⟩

/-- Outer word and recorded-pattern balancing can be imposed in the same
coloring as every eligible actual short-period event. This is the concrete
three-family LLL interface; the caller must split the outer and run-event
incident budgets before invoking it. -/
theorem outer_patterns_with_all_eligible_short_words
    {I : Type*} [Fintype I] [DecidableEq I]
    {mesh : AdaptiveMesh} {n M Ms D k h₀ shortM : ℕ} {hn : 0 < n}
    (hM : 0 < M) (hMk : M ≤ k)
    (words : Finset (Fin k → FullLabel D (Fin n) mesh.Label))
    (period : I → ℕ)
    (pattern : ∀ i, Fin (period i) → Option (FullLabel D (Fin n) mesh.Label))
    (periods : Finset ℕ) (countBound : ℕ → ℕ)
    (hrow : (100 : ℝ) ≤ (M : ℝ) / 10 - 1)
    (hperiod : ∀ i, period i ∈ periods)
    (hperiodLower : ∀ i, 200 ≤ period i)
    (hinj : ∀ i, RecordedSupport.LabelsInjective (pattern i))
    (hregular : ∀ i, period i ≤ 2 * (RecordedSupport.regularPositions (pattern i)).card)
    (hcount : ∀ b h,
      (Finset.univ.filter (fun i =>
        (∃ j, pattern i j = some b) ∧ period i = h)).card ≤ countBound h)
    {BG BI B : ℝ}
    (houter : ((k * words.card : ℕ) : ℝ) *
        Real.exp (-((M : ℝ) / 10 - 1) / 32) +
        (∑ h ∈ periods, (countBound h : ℝ) * Real.exp (-(h : ℝ) / 64)) ≤ BG)
    (hbudget : BG + BI ≤ B) (hB0 : 0 ≤ B) (hB : B ≤ 1 / 500)
    (ε δ : ℝ) (hε : 0 ≤ ε)
    (hMs : 0 < Ms) (hk : 0 < k)
    (hinc : (((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * shortM) k ^ (2 * D) : ℕ) : ℝ) *
        Real.exp (-(ε ^ 2 * δ * Ms)) ≤ BI)
    (hmargin : 2 ≤ Real.exp (ε ^ 2 * δ * Ms - 2 * k * B)) :
    ∃ color : FullLabel D (Fin n) mesh.Label → Bool,
      (∀ word ∈ words, k ≤ 10 * (OuterWordTests.lightPositions M word).card → ∀ b,
        (OuterWordTests.lightPositions M word).card ≤
          4 * ((OuterWordTests.lightPositions M word).filter
            fun j => color (word j) = b).card) ∧
      (∀ i b, (RecordedSupport.regularPositions (pattern i)).card ≤
        4 * (RecordedSupport.coloredPositions (pattern i) color b).card) ∧
      (∀ w : Fin k → FullLabel D (Fin n) mesh.Label,
        IsEligibleActualShortWord mesh (n := n) (M := shortM) (Ms := Ms) (D := D)
          (k := k) (h₀ := h₀) (hn := hn) δ w →
        color ∉ shortBad w Ms ε) := by
  classical
  let gsupport := OuterWordTests.support M hM hMk words
  let lsupport : I → Finset (FullLabel D (Fin n) mesh.Label) :=
    fun i => RecordedSupport.support (pattern i)
  let support : OuterWordTests.TestIndex M words ⊕ I → Finset _ :=
    Sum.elim gsupport lsupport
  have hlsize : ∀ i, (100 : ℝ) ≤ (lsupport i).card := by
    intro i
    have heq := RecordedSupport.support_card_eq (pattern i) (hinj i)
    have hn' : 100 ≤ (lsupport i).card := by
      dsimp only [lsupport]
      rw [heq]
      have hr := hregular i
      have hp := hperiodLower i
      omega
    exact_mod_cast hn'
  have hGsize : ∀ i, (100 : ℝ) ≤ (support i).card := by
    intro i
    cases i with
    | inl i =>
        exact ((by
          have := OuterWordTests.support_card_real_lower M hM hMk words i
          exact hrow.trans this))
    | inr i => exact hlsize i
  have hhalf : ∀ i, period i ≤ 2 * (lsupport i).card := by
    intro i
    dsimp only [lsupport]
    rw [RecordedSupport.support_card_eq (pattern i) (hinj i)]
    exact hregular i
  have hlocalcount : ∀ b h,
      (Finset.univ.filter (fun i => b ∈ lsupport i ∧ period i = h)).card ≤ countBound h := by
    intro b h
    simpa only [lsupport, RecordedSupport.mem_support] using hcount b h
  have hcard : (Fintype.card (OuterWordTests.TestIndex M words) : ℝ) ≤
      ((k * words.card : ℕ) : ℝ) := by
    exact_mod_cast OuterWordTests.testIndex_card_le M words
  have hglobal : ∀ b,
      (∑ i ∈ Finset.univ.filter (fun i => b ∈ gsupport i),
        Real.exp (-((gsupport i).card : ℝ) / 32)) ≤
        (Fintype.card (OuterWordTests.TestIndex M words) : ℝ) *
          Real.exp (-((M : ℝ) / 10 - 1) / 32) := by
    intro b
    calc
      _ ≤ ∑ i : OuterWordTests.TestIndex M words,
          Real.exp (-((gsupport i).card : ℝ) / 32) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => (Real.exp_pos _).le)
      _ ≤ _ := by
        simpa only [Finset.card_univ] using outer_total_weight_bound Finset.univ
          gsupport ((M : ℝ) / 10 - 1)
          (fun i _ => OuterWordTests.support_card_real_lower M hM hMk words i)
  have hGincident : ∀ b,
      ∑ i ∈ Finset.univ.filter (fun i => b ∈ support i),
        Real.exp (-((support i).card : ℝ) / 32) ≤ BG := by
    intro b
    have hglobal' := hglobal b
    have hword' : (Fintype.card (OuterWordTests.TestIndex M words) : ℝ) *
        Real.exp (-((M : ℝ) / 10 - 1) / 32) ≤
        ((k * words.card : ℕ) : ℝ) *
          Real.exp (-((M : ℝ) / 10 - 1) / 32) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    have hlocal := outer_local_incident_bound lsupport period periods countBound
      hperiod hhalf hlocalcount b
    dsimp only [support]
    rw [outer_sum_incident_split]
    exact (add_le_add (hglobal'.trans hword') hlocal).trans houter
  obtain ⟨color, hbalanced, havoid⟩ := all_eligible_short_words_with_balancing
    (M := shortM) support ε δ BG BI B hε hB0 hB hGsize hGincident hbudget
    hMs hk hinc hmargin
  refine ⟨color, ?_, ?_, havoid⟩
  · intro word hw hlight b
    exact OuterWordTests.supports_balance_words M hM hMk words color
      (fun i b => hbalanced (Sum.inl i) b) word hw hlight b
  · intro i b
    exact RecordedSupport.regular_card_le_four_colored (pattern i) (hinj i)
      color b (hbalanced (Sum.inr i) b)

/-- The actual anchored-pattern wrapper of the three-family LLL. It returns
an `OuterBalanced` coloring and simultaneously avoids every eligible realized
short-return event. -/
theorem exists_outer_coloring_of_eligible_counts_and_short
    {D k : ℕ} (n : ℕ) (hn : 0 < n) (A : AdaptiveMesh) (eta : ℝ)
    (lambda M : ℕ) (hM : 0 < M) (hMk : M ≤ k)
    (words : Finset (Fin k → FullLabel D (Fin n) A.Label))
    (periods : Finset ℕ) (countBound : ℕ → ℕ)
    (hrow : (100 : ℝ) ≤ (M : ℝ) / 10 - 1)
    (hperiodLower : ∀ h ∈ periods, 200 ≤ h)
    (hthrough : ∀ h ∈ periods, ∀ beta : FullLabel D (Fin n) A.Label,
      (AnchoredPatterns.through (h := h) n hn A eta lambda beta).card ≤ countBound h)
    {BG BI B : ℝ}
    (houter : ((k * words.card : ℕ) : ℝ) *
      Real.exp (-((M : ℝ) / 10 - 1) / 32) +
      (∑ h ∈ periods, (countBound h : ℝ) * Real.exp (-(h : ℝ) / 64)) ≤ BG)
    (hbudget : BG + BI ≤ B) (hB0 : 0 ≤ B) (hB : B ≤ 1 / 500)
    (Ms h₀ shortM : ℕ) (ε δ : ℝ) (hε : 0 ≤ ε)
    (hMs : 0 < Ms) (hk : 0 < k)
    (hinc : (((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget A (2 * shortM) k ^ (2 * D) : ℕ) : ℝ) *
        Real.exp (-(ε ^ 2 * δ * Ms)) ≤ BI)
    (hmargin : 2 ≤ Real.exp (ε ^ 2 * δ * Ms - 2 * k * B)) :
    ∃ color : FullLabel D (Fin n) A.Label → Bool,
      OuterBalanced n hn A eta lambda M words periods color ∧
      ∀ w : Fin k → FullLabel D (Fin n) A.Label,
        IsEligibleActualShortWord A (n := n) (M := shortM) (Ms := Ms)
          (D := D) (k := k) (h₀ := h₀) (hn := hn) δ w →
        color ∉ shortBad w Ms ε := by
  classical
  let I := EligiblePatternTests.TestIndex (D := D) n hn A eta lambda periods
  let period : I → ℕ := EligiblePatternTests.period
  let pattern : ∀ i : I, Fin (period i) → Option (FullLabel D (Fin n) A.Label) :=
    EligiblePatternTests.word
  have hcount : ∀ beta h,
      (Finset.univ.filter (fun i : I =>
        (∃ j, pattern i j = some beta) ∧ period i = h)).card ≤ countBound h := by
    intro beta h
    simpa only [EligiblePatternTests.mem_support] using
      EligiblePatternTests.incident_card_le_of_through countBound hthrough beta h
  obtain ⟨color, hglobal, hlocal, havoid⟩ :=
    outer_patterns_with_all_eligible_short_words hM hMk words period pattern periods
      countBound hrow EligiblePatternTests.period_mem
      (fun i => hperiodLower (period i) (EligiblePatternTests.period_mem i))
      EligiblePatternTests.word_labelsInjective EligiblePatternTests.word_regular_many
      hcount houter hbudget hB0 hB ε δ hε hMs hk hinc hmargin
  refine ⟨color, ⟨hglobal, ?_⟩, havoid⟩
  intro h hh t R hR b
  let p := AnchoredPatterns.recordedWord n hn A eta R lambda t
  have hp : (t, p) ∈ AnchoredPatterns.eligiblePairs n hn A eta lambda := by
    exact (AnchoredPatterns.mem_eligiblePairs n hn A eta lambda (t, p)).mpr
      ⟨R, hR, rfl⟩
  let i : I := ⟨⟨h, hh⟩, ⟨(t, p), hp⟩⟩
  have hi := hlocal i b
  change (RecordedSupport.regularPositions p).card ≤
    4 * (RecordedSupport.coloredPositions p color b).card at hi
  simpa only [p, AnchoredPatterns.recordedWord_regularPositions_eq,
    recordedWord_coloredPositions_eq] using hi

/-- A convenient analytic reduction for the third-family local-lemma margins:
exponential domination of the geometric incidence count and a unit bound
on the weighted neighbor term, both at the light cutoff `Ms`. -/
theorem all_eligible_actual_short_words_avoids_of_log_slack
    {mesh : AdaptiveMesh} {n M Ms D k h₀ : ℕ} {hn : 0 < n}
    (hMs : 0 < Ms) (hk : 0 < k) (ε δ : ℝ) (hε : 0 ≤ ε)
    (hT : (((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) ≤
        Real.exp (ε ^ 2 * δ * Ms / 2))
    (hA : 1 + Real.log 2 ≤ ε ^ 2 * δ * Ms)
    (hneighbor : 2 * k * Real.exp (-(ε ^ 2 * δ * Ms) / 2) ≤ 1) :
    ∃ ω : FullLabel D (Fin n) mesh.Label → Bool,
      ∀ w : Fin k → FullLabel D (Fin n) mesh.Label,
        IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms) (D := D) (k := k)
          (h₀ := h₀) (hn := hn) δ w →
        ω ∉ shortBad w Ms ε := by
  let A : ℝ := ε ^ 2 * δ * Ms
  let B : ℝ := Real.exp (-A / 2)
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hinc : (((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) *
        Real.exp (-A) ≤ B := by
    calc
      _ ≤ Real.exp (A / 2) * Real.exp (-A) :=
        mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
      _ = Real.exp (-A / 2) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [A]
        ring
  have hmargin : 2 ≤ Real.exp (A - 2 * k * B) := by
    have hgap : Real.log 2 ≤ A - 2 * k * B := by
      dsimp [B, A]
      linarith
    calc
      2 = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
      _ ≤ Real.exp (A - 2 * k * B) := Real.exp_le_exp.mpr hgap
  apply all_eligible_actual_short_words_avoids_of_exponential_margin hMs hk ε δ B hε hB
  · simpa [A] using hinc
  · simpa [A, B] using hmargin

/-- For the pinned selected mesh, source cutoff, and one-ninth parameter
scale, the third-family local-lemma constraints follow from explicit
coordinate-incidence and scalar margins. -/
theorem eventually_selected_third_family_avoids :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ hk : 3 ≤ k, ∀ s : OAI.QuantitativeVanDerWaerden.ConstructionModel.Data k,
        ∀ n : ℕ, ∀ hn : 0 < n, ∀ h₀ D : ℕ, 0 < h₀ → h₀ ≤ k ^ 4 →
          (D : ℝ) ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) →
          ∃ ω : FullLabel D (Fin n)
              (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk).Label → Bool,
            ∀ w : Fin k → FullLabel D (Fin n)
                (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk).Label,
              IsEligibleActualShortWord
                (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk)
                (n := n)
                (M := OAI.QuantitativeVanDerWaerden.Parameters.cutoff k)
                (Ms := OAI.QuantitativeVanDerWaerden.shortRunCodeScale k)
                (D := D) (k := k)
                (h₀ := h₀) (hn := hn)
                (δ := (1 / 2 : ℝ)) w →
              ω ∉ shortBad w (OAI.QuantitativeVanDerWaerden.shortRunCodeScale k)
                (1 / 3355443200 : ℝ) := by
  filter_upwards [_root_.OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.eventually_outer_cutoff_third_family_incidence_bound,
    OAI.QuantitativeVanDerWaerden.eventually_oneNinth_third_family_scalar_margins]
      with k hT hscalar
  intro hk s n hn h₀ D hh₀ hh₀k hD
  have hT' : (((h₀ + 1) * h₀ ^ D * k *
      OAI.QuantitativeVanDerWaerden.ShortPeriodIncidence.coordinateBudget
        (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk)
        (2 * OAI.QuantitativeVanDerWaerden.Parameters.cutoff k) k ^ (2 * D) : ℕ) : ℝ) ≤
      Real.exp (((1 / 3355443200 : ℝ) ^ 2) * (1 / 2 : ℝ) *
        OAI.QuantitativeVanDerWaerden.shortRunCodeScale k / 2) := by
    have h := hT hk s h₀ D hh₀ hh₀k hD
    have hexp : ((1 / 3355443200 : ℝ) ^ 2) * (1 / 2 : ℝ) *
        OAI.QuantitativeVanDerWaerden.shortRunCodeScale k / 2 =
        (OAI.QuantitativeVanDerWaerden.shortRunCodeScale k : ℝ) / 45035996273704960000 := by
      norm_num
      ring
    rw [hexp]
    exact h
  have hA : 1 + Real.log 2 ≤
      (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) *
        OAI.QuantitativeVanDerWaerden.shortRunCodeScale k := by
    calc
      _ ≤ (OAI.QuantitativeVanDerWaerden.shortRunCodeScale k : ℝ) / 22517998136852480000 := hscalar.1
      _ = (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) *
          OAI.QuantitativeVanDerWaerden.shortRunCodeScale k := by norm_num; ring
  have hneighbor : 2 * (k : ℝ) *
      Real.exp (-((1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) *
        OAI.QuantitativeVanDerWaerden.shortRunCodeScale k) / 2) ≤ 1 := by
    have hexp : -(((1 / 3355443200 : ℝ) ^ 2) * (1 / 2 : ℝ) *
        OAI.QuantitativeVanDerWaerden.shortRunCodeScale k) / 2 =
        -(OAI.QuantitativeVanDerWaerden.shortRunCodeScale k : ℝ) / 45035996273704960000 := by
      norm_num
      ring
    rw [hexp]
    nlinarith [hscalar.2]
  have hMs : 0 < OAI.QuantitativeVanDerWaerden.shortRunCodeScale k := by
    have hreal : (0 : ℝ) < OAI.QuantitativeVanDerWaerden.shortRunCodeScale k := by
      have hleft : 0 < 1 + Real.log 2 := by positivity
      have hcoef : (0 : ℝ) < (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) := by positivity
      have hprod : 0 < ((1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ)) *
          OAI.QuantitativeVanDerWaerden.shortRunCodeScale k := lt_of_lt_of_le hleft hA
      exact (mul_pos_iff_of_pos_left hcoef).mp hprod
    exact_mod_cast hreal
  exact all_eligible_actual_short_words_avoids_of_log_slack
    (n := n) (M := OAI.QuantitativeVanDerWaerden.Parameters.cutoff k)
    (Ms := OAI.QuantitativeVanDerWaerden.shortRunCodeScale k) (D := D) (k := k)
    (h₀ := h₀) (hn := hn) hMs (by omega : 0 < k) (1 / 3355443200) (1 / 2)
    (by norm_num) hT' hA hneighbor

/-- Instantiate the third-family avoidance theorem with the source's actual
baseline dimension and its `D ceil(log k)^2` short-period parameter. -/
theorem eventually_selected_third_family_avoids_source_parameters :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ hk : 3 ≤ k,
        ∀ s : OAI.QuantitativeVanDerWaerden.ConstructionModel.Data k,
          ∀ n : ℕ, ∀ hn : 0 < n,
            ∃ ω : FullLabel
                (_root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k) (Fin n)
                (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk).Label → Bool,
              ∀ w : Fin k → FullLabel
                  (_root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k) (Fin n)
                  (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk).Label,
                IsEligibleActualShortWord
                  (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk)
                  (n := n)
                  (M := _root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff k)
                  (Ms := OAI.QuantitativeVanDerWaerden.shortRunCodeScale k)
                  (D := _root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k)
                  (k := k)
                  (h₀ := OAI.QuantitativeVanDerWaerden.sourceShortPeriodCutoff k)
                  (hn := hn) (δ := (1 / 2 : ℝ)) w →
                ω ∉ shortBad w (OAI.QuantitativeVanDerWaerden.shortRunCodeScale k)
                  (1 / 3355443200 : ℝ) := by
  filter_upwards [eventually_selected_third_family_avoids,
      OAI.QuantitativeVanDerWaerden.eventually_source_short_period_parameters]
      with k havoid hparams
  intro hk s n hn
  rcases hparams hk with ⟨hh₀, hh₀k, hD⟩
  exact havoid hk s n hn
    (OAI.QuantitativeVanDerWaerden.sourceShortPeriodCutoff k)
    (_root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k)
    hh₀ hh₀k hD

/-- Every eligible return word at the selected mesh is covered when the period
cutoff is taken to be the unconditional `gap_le` bound `2 * M` of
`IsHeavyLabelReturn`. -/
theorem eventually_selected_third_family_avoids_all_return_words :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∀ hk : 3 ≤ k,
        ∀ s : OAI.QuantitativeVanDerWaerden.ConstructionModel.Data k,
          ∀ n : ℕ, ∀ hn : 0 < n,
            ∃ ω : FullLabel
                (_root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k) (Fin n)
                (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk).Label → Bool,
              ∀ w : Fin k → FullLabel
                  (_root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k) (Fin n)
                  (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk).Label,
                IsEligibleActualShortWord
                  (OAI.QuantitativeVanDerWaerden.ConstructionModel.mesh s hk)
                  (n := n)
                  (M := _root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff k)
                  (Ms := OAI.QuantitativeVanDerWaerden.shortRunCodeScale k)
                  (D := _root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k)
                  (k := k)
                  (h₀ := 2 * _root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff k)
                  (hn := hn) (δ := (1 / 2 : ℝ)) w →
                ω ∉ shortBad w (OAI.QuantitativeVanDerWaerden.shortRunCodeScale k)
                  (1 / 3355443200 : ℝ) := by
  filter_upwards [eventually_selected_third_family_avoids,
      OAI.QuantitativeVanDerWaerden.eventually_source_short_period_parameters,
      OAI.QuantitativeVanDerWaerden.eventually_twice_source_cutoff_le_pow4]
      with k havoid hparams hcut
  intro hk s n hn
  rcases hparams hk with ⟨_, _, hD⟩
  rcases hcut hk with ⟨hh₀, hh₀k⟩
  have hh₀' : 0 < 2 * _root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff k := hh₀
  exact havoid hk s n hn
    (2 * _root_.OAI.QuantitativeVanDerWaerden.Parameters.cutoff k)
    (_root_.OAI.QuantitativeVanDerWaerden.Parameters.dimension k)
    hh₀' hh₀k hD

end OAI.QuantitativeVanDerWaerden


