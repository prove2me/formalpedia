-- Prove2me | Definitions.hex_f4.hex_68.Def_VSubmissionRecordFlipCover
-- name    : VSubmissionRecordFlipCover
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:29:33.381612+00:00
-- url     : https://prove2.me/theorems/f4687c40-7c77-5471-8810-ef757ae08a6f
-- title:
--   Van der Waerden module Submission.Record.FlipCover
-- statement:
--   Module `Submission.Record.FlipCover` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Definitions.hex_6e.hex_56.Def_VSubmissionOAICombinatoricsProgressionColoringPerturbation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Finite interfaces between the literal key geometry and the inner randomized
perturbation. In particular the split is by distinct keys, not positions. -/
namespace OAI.QuantitativeVanDerWaerden

open scoped BigOperators

/-- A multiplicity-two cap remains valid on every restricted set of positions. -/
theorem card_le_two_mul_keys {Key : Type*} [DecidableEq Key] {k : ℕ} (key : Fin k → Key)
    (hmult : ∀ a, (Finset.univ.filter (fun j => key j = a)).card ≤ 2)
    (J : Finset (Fin k)) : J.card ≤ 2 * (J.image key).card := by
  classical
  calc
    J.card = ∑ a ∈ J.image key, (J.filter (fun j => key j = a)).card :=
      Finset.card_eq_sum_card_image key J
    _ ≤ ∑ _a ∈ J.image key, 2 := by
      apply Finset.sum_le_sum
      intro a _
      apply le_trans (Finset.card_le_card ?_) (hmult a)
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    _ = _ := by simp [Nat.mul_comm]

/-- Generic partition of keys appearing at opposite positions into repeated
and singleton fibers. The rank-argument split below instead uses the supplied
geometric collision classes, which also include singleton keys in those
classes. -/
theorem repeated_or_single_flip_cover {Key : Type*} [DecidableEq Key] {k A B : ℕ}
    (key : Fin k → Key) (J : Finset (Fin k))
    (hsize : A + B ≤ (J.image key).card + 1) :
    let R := J.filter (fun j => 1 < (Finset.univ.filter (fun i => key i = key j)).card)
    let F := J.filter (fun j => (Finset.univ.filter (fun i => key i = key j)).card ≤ 1)
    (∃ S ⊆ R.image key, S.card = A) ∨ B ≤ (F.image key).card := by
  classical
  dsimp only
  let R := J.filter (fun j => 1 < (Finset.univ.filter (fun i => key i = key j)).card)
  let F := J.filter (fun j => (Finset.univ.filter (fun i => key i = key j)).card ≤ 1)
  by_cases hA : A ≤ (R.image key).card
  · exact Or.inl (Finset.exists_subset_card_eq hA)
  · right
    have hcover : J.image key ⊆ R.image key ∪ F.image key := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      by_cases hr : 1 < (Finset.univ.filter (fun j => key j = key i)).card
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem key (Finset.mem_filter.mpr ⟨hi, hr⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem key
          (Finset.mem_filter.mpr ⟨hi, Nat.le_of_not_gt hr⟩))
    have hsum : (J.image key).card ≤ (R.image key).card + (F.image key).card := by
      calc
        (J.image key).card ≤ (R.image key ∪ F.image key).card := Finset.card_le_card hcover
        _ ≤ (R.image key).card + (F.image key).card := Finset.card_union_le _ _
    have hR : (R.image key).card < A := Nat.lt_of_not_ge hA
    simp only [F] at hsum ⊢
    omega

/-- The keys opposite a target which lie in specified collision classes. -/
noncomputable def collisionOppositeKeys {Key : Type*} [Fintype Key] [DecidableEq Key]
    {k : ℕ} (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (collisionKeys : Finset Key) : Finset Key :=
  (SparsePerturbation.oppositeKeys σ b).filter (fun a => a ∈ collisionKeys)

/-- Positions whose key repeats in the finite word. -/
noncomputable def repeatedKeyPositions {Key : Type*} [Fintype Key]
    [DecidableEq Key] {k : ℕ} (key : Fin k → Key) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i =>
    1 < (Finset.univ.filter fun j => key j = key i).card

/-- Residues of positions whose key repeats. -/
noncomputable def repeatedKeyResidues {Key : Type*} [Fintype Key]
    [DecidableEq Key] {k h : ℕ} (key : Fin k → Key) : Finset ℕ := by
  classical
  exact (repeatedKeyPositions key).image fun i => i.val % h

/-- The union of residue classes that contain repeated keys. This includes
singleton-key positions sharing a collision class. -/
noncomputable def residueCollisionPositions {Key : Type*} [Fintype Key]
    [DecidableEq Key] {k h : ℕ} (key : Fin k → Key) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun j =>
    j.val % h ∈ repeatedKeyResidues (h := h) key

/-- A return-gap divisor forces equal box labels to have equal index
residues. The only geometric input is that every repeated-box gap is divisible
by `h`; this is the direct gcd property used in the source argument. -/
theorem box_return_divisor_residue {Box Key : Type*} {k h : ℕ}
    (box : Fin k → Box) (key : Fin k → Key)
    (hkey : ∀ i j, key i = key j → box i = box j)
    (hgap : ∀ i j, i.val ≤ j.val → box i = box j → h ∣ j.val - i.val) :
    ∀ i j, key i = key j → i.val % h = j.val % h := by
  intro i j heq
  have hbox := hkey i j heq
  by_cases hij : i.val ≤ j.val
  · have hd := hgap i j hij hbox
    have hdecomp : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
    rw [← hdecomp, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero]
    simp only [Nat.mod_mod]
  · have hji : j.val < i.val := by omega
    have hd := hgap j i (Nat.le_of_lt hji) hbox.symm
    have hdecomp : j.val + (i.val - j.val) = i.val := Nat.add_sub_of_le (by omega)
    have hmod := congrArg (fun n => n % h) (hdecomp)
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero] at hmod
    simpa only [Nat.mod_mod] using hmod.symm

/-- The gcd of all forward gaps between equal box labels divides every such
gap. This finite definition is the return-gap gcd from the geometric source;
zero gaps are included harmlessly. -/
theorem boxReturnGapGcd_dvd {Box : Type*} [DecidableEq Box] {k : ℕ}
    (box : Fin k → Box)
    {i j : Fin k} (hij : i.val ≤ j.val) (hbox : box i = box j) :
    let h := Finset.univ.gcd (fun p : Fin k × Fin k =>
      if p.1.val ≤ p.2.val ∧ box p.1 = box p.2 then p.2.val - p.1.val else 0)
    h ∣ j.val - i.val := by
  classical
  dsimp only
  let f : Fin k × Fin k → ℕ := fun p =>
    if p.1.val ≤ p.2.val ∧ box p.1 = box p.2 then p.2.val - p.1.val else 0
  have hd : (Finset.univ.gcd f) ∣ f (i, j) :=
    Finset.gcd_dvd (Finset.mem_univ (i, j))
  have hijFin : i ≤ j := Fin.le_iff_val_le_val.mpr hij
  simpa [f, hijFin, hbox] using hd

/-- For literal `(box, band)` keys, a return-gap divisor of the box labels
already separates the positions into residue classes; the auxiliary integer
band cannot create additional cross-class collisions. -/
theorem pair_box_return_divisor_residue {Box Band : Type*} {k h : ℕ}
    (key : Fin k → Box × Band)
    (hgap : ∀ i j, i.val ≤ j.val → (key i).1 = (key j).1 →
      h ∣ j.val - i.val) :
    ∀ i j, key i = key j → i.val % h = j.val % h := by
  apply box_return_divisor_residue (fun i => (key i).1) key
  · intro i j heq
    exact congrArg Prod.fst heq
  · exact hgap

/-- Literal `(box, band)` keys induce exactly the needed residue congruence
when the modulus is the gcd of the observed same-box return gaps. -/
theorem pair_key_gcd_residue {Box Band : Type*} [DecidableEq Box]
    {k : ℕ} (key : Fin k → Box × Band) :
    let h := Finset.univ.gcd (fun p : Fin k × Fin k =>
      if p.1.val ≤ p.2.val ∧ (key p.1).1 = (key p.2).1
      then p.2.val - p.1.val else 0)
    ∀ i j, key i = key j → i.val % h = j.val % h := by
  dsimp only
  have hfirst : ∀ i j, key i = key j → (key i).1 = (key j).1 := by
    intro i j heq
    exact congrArg Prod.fst heq
  have hgap : ∀ i j, i.val ≤ j.val → (key i).1 = (key j).1 →
      (Finset.univ.gcd (fun p : Fin k × Fin k =>
        if p.1.val ≤ p.2.val ∧ (key p.1).1 = (key p.2).1
        then p.2.val - p.1.val else 0)) ∣ j.val - i.val := by
    intro i j hij hbox
    exact boxReturnGapGcd_dvd (fun i => (key i).1)
      (Fin.le_iff_val_le_val.mpr hij) hbox
  exact box_return_divisor_residue (fun i => (key i).1) key hfirst hgap

/-- If equal keys have equal residues, every occurrence of a repeated key is
inside the union of collision residue classes. -/
theorem residueCollisionPositions_complete {Key : Type*} [Fintype Key]
    [DecidableEq Key] {k : ℕ} (h : ℕ) (key : Fin k → Key)
    (hres : ∀ i j, key i = key j → i.val % h = j.val % h) :
    ∀ a, 1 < (Finset.univ.filter fun j : Fin k => key j = a).card →
      ∀ j, key j = a → j ∈ residueCollisionPositions (h := h) key := by
  classical
  intro a hrep j hj
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun i : Fin k => key i = a).card)
  have hia : key i = a := (Finset.mem_filter.mp hi).2
  have hir : i ∈ repeatedKeyPositions key := by
    unfold repeatedKeyPositions
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [hia] using hrep
  have hmod := hres i j (hia.trans hj.symm)
  have hresmem : j.val % h ∈ repeatedKeyResidues (h := h) key := by
    unfold repeatedKeyResidues
    exact Finset.mem_image.mpr ⟨i, hir, hmod⟩
  change j ∈ residueCollisionPositions (h := h) key
  unfold residueCollisionPositions
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hresmem⟩

/-- Keys represented at one or more positions of the supplied collision
classes. Unlike `repeatedSignatureKeys`, this retains singleton keys that lie
in a collision class, as required by the source rank split. -/
noncomputable def collisionPositionKeys {Key : Type*} [DecidableEq Key]
    {k : ℕ} (σ : SparsePerturbation.Signature Key k)
    (collisionPositions : Finset (Fin k)) : Finset Key :=
  collisionPositions.image (fun j => (σ j).2)

/-- The keys which repeat somewhere in a finite signature. These are a
canonical subset of the geometric collision classes, and provide a useful
certificate family without encoding singleton keys in those classes. -/
noncomputable def repeatedSignatureKeys {Key : Type*} [Fintype Key]
    [DecidableEq Key] {k : ℕ} (σ : SparsePerturbation.Signature Key k) : Finset Key := by
  classical
  exact Finset.univ.filter (fun a : Key =>
    1 < (Finset.univ.filter fun j : Fin k => (σ j).2 = a).card)

/-- A key outside `repeatedSignatureKeys` has a singleton fiber. -/
theorem signatureKey_fiber_le_one_of_not_repeated
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (σ : SparsePerturbation.Signature Key k) {a : Key}
    (ha : a ∉ repeatedSignatureKeys σ) :
    (Finset.univ.filter fun j : Fin k => (σ j).2 = a).card ≤ 1 := by
  by_contra h
  have hgt : 1 < (Finset.univ.filter fun j : Fin k => (σ j).2 = a).card := by omega
  have hmem : a ∈ repeatedSignatureKeys σ := by
    unfold repeatedSignatureKeys
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
  exact ha hmem

/-- In a key family whose multiplicity is at most two, keys outside the
collision classes have multiplicity at most one, so the number of opposite
positions is at most the number of opposite keys plus the number of opposite
collision keys. -/
theorem oppositePositions_card_le_key_plus_collision
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (collisionKeys : Finset Key)
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (houtside : ∀ a, a ∉ collisionKeys →
      (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 1) :
    (SparsePerturbation.oppositePositions σ b).card ≤
      (SparsePerturbation.oppositeKeys σ b).card +
        (collisionOppositeKeys σ b collisionKeys).card := by
  classical
  let key : Fin k → Key := fun j => (σ j).2
  let J := SparsePerturbation.oppositePositions σ b
  let K := SparsePerturbation.oppositeKeys σ b
  let I := collisionOppositeKeys σ b collisionKeys
  have hmain : J.card ≤ K.card + I.card := by
    rw [Finset.card_eq_sum_card_image key J]
    change (∑ a ∈ K, (J.filter fun j => key j = a).card) ≤ _
    calc
      (∑ a ∈ K, (J.filter fun j => key j = a).card) ≤
          ∑ a ∈ K, (1 + if a ∈ collisionKeys then 1 else 0) := by
        apply Finset.sum_le_sum
        intro a ha
        by_cases hc : a ∈ collisionKeys
        · have hfiber := Finset.card_le_card (show
            J.filter (fun j => key j = a) ⊆
              Finset.univ.filter (fun j => key j = a) from by
                intro j hj
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          have htwo : (Finset.univ.filter (fun j => key j = a)).card ≤ 2 := by
            simpa [key] using hmult a
          simp [hc]
          omega
        · have hfiber := Finset.card_le_card (show
            J.filter (fun j => key j = a) ⊆
              Finset.univ.filter (fun j => key j = a) from by
                intro j hj
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          have hone : (Finset.univ.filter (fun j => key j = a)).card ≤ 1 := by
            simpa [key] using houtside a hc
          simp [hc]
          omega
      _ = K.card + I.card := by
        have hfilter : K ∩ collisionKeys = K.filter (fun a => a ∈ collisionKeys) := by
          ext a
          simp
        simp [I, K, collisionOppositeKeys, Finset.sum_add_distrib,
          Finset.sum_ite_mem, hfilter]
  simpa [I, K] using hmain

/-- If no key occurs more than once, opposite positions and opposite keys
have the same cardinality. Thus a rich target event forces at least the
corresponding number of distinct key flips, the no-repeated-key branch of the
rich-event estimate. -/
theorem oppositePositions_card_le_oppositeKeys_of_multiplicity_one
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 1) :
    (SparsePerturbation.oppositePositions σ b).card ≤
      (SparsePerturbation.oppositeKeys σ b).card := by
  have htwo : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2 := by
    intro a
    exact (hmult a).trans (by omega)
  have hpos := oppositePositions_card_le_key_plus_collision σ b ∅ htwo
    (by intro a ha; simpa using hmult a)
  simpa [collisionOppositeKeys] using hpos

/-- A rich signature with multiplicity-one keys has an event probability
bounded by the Bernoulli weight of `ceil (γ k)` forced distinct flips. -/
theorem target_probability_le_of_multiplicity_one_of_richness
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (p γ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 1)
    (hrich : γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (SparsePerturbation.targetEvent σ b) ≤ p ^ Nat.ceil (γ * (k : ℝ)) := by
  have hceil : Nat.ceil (γ * (k : ℝ)) ≤
      (SparsePerturbation.oppositePositions σ b).card := by
    have h := Nat.ceil_mono hrich
    simpa using h
  have hkeys := oppositePositions_card_le_oppositeKeys_of_multiplicity_one σ b hmult
  have hkeyceil : Nat.ceil (γ * (k : ℝ)) ≤
      (SparsePerturbation.oppositeKeys σ b).card := hceil.trans hkeys
  calc
    _ ≤ p ^ (SparsePerturbation.oppositeKeys σ b).card :=
      SparsePerturbation.target_probability_le_flip_pow hp hp1 σ b
    _ ≤ p ^ Nat.ceil (γ * (k : ℝ)) :=
      pow_le_pow_of_le_one hp hp1 hkeyceil

/-- For keys with multiplicity at most two, a rich set of opposite positions
forces at least half as many distinct opposite-key flips. This is weaker than
the rank-sensitive certificate split, but gives a uniform fallback estimate. -/
theorem target_probability_le_of_multiplicity_two_of_richness
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (p γ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (hmult : ∀ a, (Finset.univ.filter (fun j : Fin k => (σ j).2 = a)).card ≤ 2)
    (hrich : γ * (k : ℝ) ≤
      (SparsePerturbation.oppositePositions σ b).card) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (SparsePerturbation.targetEvent σ b) ≤ p ^ Nat.ceil (γ * (k : ℝ) / 2) := by
  let J := SparsePerturbation.oppositePositions σ b
  let K := SparsePerturbation.oppositeKeys σ b
  have hkeys : J.card ≤ 2 * K.card := by
    change J.card ≤ 2 * (J.image (fun j => (σ j).2)).card
    exact card_le_two_mul_keys (fun j => (σ j).2) hmult J
  have hkeysR : (J.card : ℝ) ≤ 2 * (K.card : ℝ) := by
    exact_mod_cast hkeys
  have hhalf : γ * (k : ℝ) / 2 ≤ (K.card : ℝ) := by
    dsimp [J, K] at hrich hkeysR ⊢
    nlinarith
  have hceil : Nat.ceil (γ * (k : ℝ) / 2) ≤ K.card := by
    have h := Nat.ceil_mono hhalf
    simpa using h
  calc
    _ ≤ p ^ K.card :=
      SparsePerturbation.target_probability_le_flip_pow hp hp1 σ b
    _ ≤ p ^ Nat.ceil (γ * (k : ℝ) / 2) :=
      pow_le_pow_of_le_one hp hp1 hceil

/-- Union bound for a finite family of rich signatures with multiplicity-two
keys. The rank-sensitive certificate estimate is needed when this coarse
half-richness exponent cannot pay for the progression-code entropy. -/
theorem multiplicity_two_rich_signature_union_bound
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (p γ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (signatures : Finset (SparsePerturbation.Signature Key k)) (b : Bool)
    (hmult : ∀ σ ∈ signatures, ∀ a,
      (Finset.univ.filter (fun j : Fin k => (σ j).2 = a)).card ≤ 2)
    (hrich : ∀ σ ∈ signatures,
      γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (signatures.biUnion fun σ => SparsePerturbation.targetEvent σ b) ≤
      (signatures.card : ℝ) * p ^ Nat.ceil (γ * (k : ℝ) / 2) := by
  classical
  have hw := FiniteProbability.bernoulliWeight_nonneg (Key := Key) hp (by linarith)
  calc
    _ ≤ ∑ σ ∈ signatures,
        FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
          (SparsePerturbation.targetEvent σ b) :=
      FiniteProbability.prob_biUnion_le hw signatures _
    _ ≤ ∑ _σ ∈ signatures, p ^ Nat.ceil (γ * (k : ℝ) / 2) := by
      apply Finset.sum_le_sum
      intro σ hσ
      exact target_probability_le_of_multiplicity_two_of_richness p γ hp hp1 σ b
        (hmult σ hσ) (hrich σ hσ)
    _ = _ := by simp [mul_comm]

/-- Union bound for any finite family of rich signatures whose keys are all
nonrepeating. This isolates the no-repeat term in the rich-event estimate. -/
theorem no_repeated_rich_signature_union_bound
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (p γ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (signatures : Finset (SparsePerturbation.Signature Key k)) (b : Bool)
    (hmult : ∀ σ ∈ signatures, ∀ a,
      (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 1)
    (hrich : ∀ σ ∈ signatures,
      γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (signatures.biUnion fun σ => SparsePerturbation.targetEvent σ b) ≤
      (signatures.card : ℝ) * p ^ Nat.ceil (γ * (k : ℝ)) := by
  classical
  have hw := FiniteProbability.bernoulliWeight_nonneg (Key := Key) hp (by linarith)
  calc
    _ ≤ ∑ σ ∈ signatures,
        FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
          (SparsePerturbation.targetEvent σ b) :=
      FiniteProbability.prob_biUnion_le hw signatures _
    _ ≤ ∑ _σ ∈ signatures, p ^ Nat.ceil (γ * (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro σ hσ
      exact target_probability_le_of_multiplicity_one_of_richness p γ hp hp1 σ b
        (hmult σ hσ) (hrich σ hσ)
    _ = _ := by simp [mul_comm]

/-- Count a no-repeat rich family from any explicit cardinality budget. This
is the form used when the family is indexed by a finite progression/code
space rather than by an abstract set of signatures. -/
theorem no_repeated_rich_signature_union_bound_of_card
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k N : ℕ}
    (p γ : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (signatures : Finset (SparsePerturbation.Signature Key k)) (b : Bool)
    (hmult : ∀ σ ∈ signatures, ∀ a,
      (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 1)
    (hrich : ∀ σ ∈ signatures,
      γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card)
    (hcard : signatures.card ≤ N) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (signatures.biUnion fun σ => SparsePerturbation.targetEvent σ b) ≤
      (N : ℝ) * p ^ Nat.ceil (γ * (k : ℝ)) := by
  have hbase := no_repeated_rich_signature_union_bound p γ hp hp1
    signatures b hmult hrich
  have hcardR : (signatures.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ (signatures.card : ℝ) * p ^ Nat.ceil (γ * (k : ℝ)) := hbase
    _ ≤ (N : ℝ) * p ^ Nat.ceil (γ * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hcardR (pow_nonneg hp _)

/-- The rank-split dichotomy at the level of opposite positions. In collision
classes a key can account for one extra opposite position; outside them it
cannot. The geometric counting input is precisely `hpositionBound`. Thus
large collision-class key sets yield a certificate, while the other branch
forces `B` distinct keys overall. -/
theorem rich_flip_certificate_or_total_flips
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (collisionKeys : Finset Key)
    (hpositionBound : (SparsePerturbation.oppositePositions σ b).card ≤
      (collisionOppositeKeys σ b collisionKeys).card +
        (SparsePerturbation.oppositeKeys σ b).card)
    (hthreshold : A + B ≤ (SparsePerturbation.oppositePositions σ b).card + 1) :
    (∃ S : Finset Key, S ⊆ collisionOppositeKeys σ b collisionKeys ∧
      S.card = A ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ A) ∨
    B ≤ (SparsePerturbation.oppositeKeys σ b).card := by
  classical
  let I := collisionOppositeKeys σ b collisionKeys
  let K := SparsePerturbation.oppositeKeys σ b
  by_cases hA : A ≤ I.card
  · obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq hA
    have hforce : S ⊆ K := by
      intro a ha
      exact (Finset.mem_filter.mp (hS ha)).1
    have hsubcard : S.card ≤ K.card := Finset.card_le_card hforce
    have hpow1 : p ^ K.card ≤ p ^ S.card := pow_le_pow_of_le_one hp hp1 hsubcard
    have hpow2 : p ^ S.card ≤ p ^ A := pow_le_pow_of_le_one hp hp1 (by omega)
    exact Or.inl ⟨S, by simpa [I, collisionOppositeKeys] using hS, hScard,
      (SparsePerturbation.target_probability_le_flip_pow hp hp1 σ b).trans
        (hpow1.trans hpow2)⟩
  · have hI : I.card < A := Nat.lt_of_not_ge hA
    have hbound : (SparsePerturbation.oppositePositions σ b).card ≤ I.card + K.card := by
      simpa [I, K] using hpositionBound
    right
    change B ≤ K.card
    have hth : A + B ≤ (SparsePerturbation.oppositePositions σ b).card + 1 := hthreshold
    omega

/-- The rank-split dichotomy with its multiplicity hypotheses exposed:
repeated keys have multiplicity at most two, while every key outside the
collision classes is unique. -/
theorem rich_flip_certificate_or_total_flips_of_geometry
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (collisionKeys : Finset Key)
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (houtside : ∀ a, a ∉ collisionKeys →
      (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 1)
    (hthreshold : A + B ≤ (SparsePerturbation.oppositePositions σ b).card + 1) :
    (∃ S : Finset Key, S ⊆ collisionOppositeKeys σ b collisionKeys ∧
      S.card = A ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ A) ∨
    B ≤ (SparsePerturbation.oppositeKeys σ b).card := by
  apply rich_flip_certificate_or_total_flips p hp hp1 σ b collisionKeys
  · simpa [Nat.add_comm] using
      oppositePositions_card_le_key_plus_collision σ b collisionKeys hmult houtside
  · exact hthreshold

/-- The sum of two natural ceilings exceeds the ceiling of the sum by at most
one. This is the rounding margin used when the rich fraction is split. -/
theorem nat_ceil_add_le_ceil_add_one (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Nat.ceil x + Nat.ceil y ≤ Nat.ceil (x + y) + 1 := by
  have hx' : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hy' : (Nat.ceil y : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
  have hxy : x + y ≤ (Nat.ceil (x + y) : ℝ) := Nat.le_ceil (x + y)
  have hcast : ((Nat.ceil x + Nat.ceil y : ℕ) : ℝ) <
      ((Nat.ceil (x + y) + 2 : ℕ) : ℝ) := by
    norm_num
    linarith
  have hnat : Nat.ceil x + Nat.ceil y < Nat.ceil (x + y) + 2 := by
    exact_mod_cast hcast
  omega

/-- Convenient form of the rich-event split using the canonical repeated-key
set. The certificate consists only of repeated opposite keys; if there are too
few, richness forces the stated number of total distinct flipped keys. -/
theorem rich_flip_certificate_or_repeated_keys
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (hthreshold : A + B ≤ (SparsePerturbation.oppositePositions σ b).card + 1) :
    (∃ S : Finset Key, S ⊆ collisionOppositeKeys σ b (repeatedSignatureKeys σ) ∧
      S.card = A ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ A) ∨
    B ≤ (SparsePerturbation.oppositeKeys σ b).card := by
  apply rich_flip_certificate_or_total_flips_of_geometry
      p hp hp1 σ b (repeatedSignatureKeys σ) hmult
  · intro a ha
    exact signatureKey_fiber_le_one_of_not_repeated σ ha
  · exact hthreshold

/-- If every repeated key is wholly represented inside the designated
collision positions, then keys absent from those positions have singleton
fibers. -/
theorem collisionPositionKeys_fiber_le_one_of_complete
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (σ : SparsePerturbation.Signature Key k)
    (collisionPositions : Finset (Fin k))
    (hcomplete : ∀ a, 1 < (Finset.univ.filter (fun j : Fin k => (σ j).2 = a)).card →
      ∀ j, (σ j).2 = a → j ∈ collisionPositions)
    {a : Key} (ha : a ∉ collisionPositionKeys σ collisionPositions) :
    (Finset.univ.filter (fun j : Fin k => (σ j).2 = a)).card ≤ 1 := by
  by_contra h
  have htwo : 1 < (Finset.univ.filter (fun j : Fin k => (σ j).2 = a)).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter (fun j : Fin k => (σ j).2 = a)).card)
  have hjkey : (σ j).2 = a := (Finset.mem_filter.mp hj).2
  have hjclass := hcomplete a htwo j hjkey
  have hamem : a ∈ collisionPositionKeys σ collisionPositions := by
    unfold collisionPositionKeys
    exact Finset.mem_image.mpr ⟨j, hjclass, hjkey⟩
  exact ha hamem

/-- Exact source-style split by keys in designated collision classes. The
class-key set includes singleton keys at collision positions; if it has too
few flipped keys, richness forces the complementary number of total flipped
keys. `houtside` is the geometric fact that a key absent from the classes has
no repetition. -/
theorem rich_flip_certificate_or_collision_class_keys
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (collisionPositions : Finset (Fin k))
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (houtside : ∀ a, a ∉ collisionPositionKeys σ collisionPositions →
      (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 1)
    (hthreshold : A + B ≤ (SparsePerturbation.oppositePositions σ b).card + 1) :
    (∃ S : Finset Key,
      S ⊆ collisionOppositeKeys σ b (collisionPositionKeys σ collisionPositions) ∧
      S.card = A ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ A) ∨
    B ≤ (SparsePerturbation.oppositeKeys σ b).card := by
  exact rich_flip_certificate_or_total_flips_of_geometry p hp hp1 σ b
    (collisionPositionKeys σ collisionPositions) hmult houtside hthreshold

/-- The source-style finite split from a completed collision-class set,
without separately carrying the outside-singleton consequence. -/
theorem rich_flip_certificate_or_collision_class_keys_of_complete
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (collisionPositions : Finset (Fin k))
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (hcomplete : ∀ a, 1 < (Finset.univ.filter (fun j : Fin k => (σ j).2 = a)).card →
      ∀ j, (σ j).2 = a → j ∈ collisionPositions)
    (hthreshold : A + B ≤ (SparsePerturbation.oppositePositions σ b).card + 1) :
    (∃ S : Finset Key,
      S ⊆ collisionOppositeKeys σ b (collisionPositionKeys σ collisionPositions) ∧
      S.card = A ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ A) ∨
    B ≤ (SparsePerturbation.oppositeKeys σ b).card := by
  apply rich_flip_certificate_or_collision_class_keys p hp hp1 σ b
    collisionPositions hmult
  · intro a ha
    exact collisionPositionKeys_fiber_le_one_of_complete σ collisionPositions
      hcomplete ha
  · exact hthreshold

/-- A common-return congruence on equal keys canonically generates the
collision classes: take every residue containing a repeated key. The resulting
classes include all repeated-key fibers, while also retaining singleton keys
in those classes. -/
theorem rich_flip_certificate_or_collision_class_keys_of_residue_return
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B h : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (hres : ∀ i j, (σ i).2 = (σ j).2 → i.val % h = j.val % h)
    (hthreshold : A + B ≤ (SparsePerturbation.oppositePositions σ b).card + 1) :
    (∃ S : Finset Key,
      S ⊆ collisionOppositeKeys σ b
        (collisionPositionKeys σ (residueCollisionPositions (h := h) (fun j => (σ j).2))) ∧
      S.card = A ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ A) ∨
    B ≤ (SparsePerturbation.oppositeKeys σ b).card := by
  apply rich_flip_certificate_or_collision_class_keys_of_complete p hp hp1 σ b
    (residueCollisionPositions (h := h) (fun j => (σ j).2)) hmult
  · exact residueCollisionPositions_complete h (fun j => (σ j).2) hres
  · exact hthreshold

/-- The full collision-class split with the exact rounded source
thresholds. -/
theorem rich_flip_certificate_or_collision_class_keys_of_richness
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (collisionPositions : Finset (Fin k))
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (houtside : ∀ a, a ∉ collisionPositionKeys σ collisionPositions →
      (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 1)
    (γ θ : ℝ) (hθ0 : 0 ≤ θ) (hθγ : θ ≤ γ)
    (hrich : γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card) :
    (∃ S : Finset Key,
      S ⊆ collisionOppositeKeys σ b (collisionPositionKeys σ collisionPositions) ∧
      S.card = Nat.ceil (θ * (k : ℝ)) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ Nat.ceil (θ * (k : ℝ))) ∨
    Nat.ceil ((γ - θ) * (k : ℝ)) ≤
      (SparsePerturbation.oppositeKeys σ b).card := by
  have hy : 0 ≤ (γ - θ) * (k : ℝ) := by positivity
  have hceilSum := nat_ceil_add_le_ceil_add_one
    (θ * (k : ℝ)) ((γ - θ) * (k : ℝ)) (by positivity) hy
  have hsum : θ * (k : ℝ) + (γ - θ) * (k : ℝ) = γ * (k : ℝ) := by ring
  have hceilRich : Nat.ceil (γ * (k : ℝ)) ≤
      (SparsePerturbation.oppositePositions σ b).card := by
    have h := Nat.ceil_mono hrich
    simpa using h
  have hthreshold : Nat.ceil (θ * (k : ℝ)) + Nat.ceil ((γ - θ) * (k : ℝ)) ≤
      (SparsePerturbation.oppositePositions σ b).card + 1 := by
    calc
      _ ≤ Nat.ceil (θ * (k : ℝ) + (γ - θ) * (k : ℝ)) + 1 := hceilSum
      _ = Nat.ceil (γ * (k : ℝ)) + 1 := by rw [hsum]
      _ ≤ _ := Nat.add_le_add_right hceilRich 1
  exact rich_flip_certificate_or_collision_class_keys p hp hp1 σ b
    collisionPositions hmult houtside hthreshold

/-- The rounded rank split specialized to collision classes generated by a
common-return congruence. This is the finite theorem needed by the source's
rank argument once its return geometry supplies `hres`. -/
theorem rich_flip_certificate_or_residue_return_of_richness
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k h : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (hres : ∀ i j, (σ i).2 = (σ j).2 → i.val % h = j.val % h)
    (γ θ : ℝ) (hθ0 : 0 ≤ θ) (hθγ : θ ≤ γ)
    (hrich : γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card) :
    (∃ S : Finset Key,
      S ⊆ collisionOppositeKeys σ b
        (collisionPositionKeys σ (residueCollisionPositions (h := h) (fun j => (σ j).2))) ∧
      S.card = Nat.ceil (θ * (k : ℝ)) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ Nat.ceil (θ * (k : ℝ))) ∨
    Nat.ceil ((γ - θ) * (k : ℝ)) ≤
      (SparsePerturbation.oppositeKeys σ b).card := by
  let C := residueCollisionPositions (h := h) (fun j => (σ j).2)
  have hcomplete := residueCollisionPositions_complete h (fun j => (σ j).2) hres
  have houtside : ∀ a, a ∉ collisionPositionKeys σ C →
      (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 1 := by
    intro a ha
    exact collisionPositionKeys_fiber_le_one_of_complete σ C hcomplete ha
  exact rich_flip_certificate_or_collision_class_keys_of_richness
    p hp hp1 σ b C hmult houtside γ θ hθ0 hθγ hrich

/-- Bridge literal `(box, band)` progression keys to the finite-key
signature used by the Bernoulli argument. If equality of encoded signature keys
reflects equality of raw literal keys, the box-return gcd supplies the residue
classes automatically. -/
theorem rich_flip_certificate_or_box_return_gcd_of_richness
    {Key Box Band : Type*} [Fintype Key] [DecidableEq Key] [DecidableEq Box]
    {k : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (rawKey : Fin k → Box × Band)
    (hraw : ∀ i j, (σ i).2 = (σ j).2 → rawKey i = rawKey j)
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (γ θ : ℝ) (hθ0 : 0 ≤ θ) (hθγ : θ ≤ γ)
    (hrich : γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card) :
    let h := Finset.univ.gcd (fun q : Fin k × Fin k =>
      if q.1.val ≤ q.2.val ∧ (rawKey q.1).1 = (rawKey q.2).1
      then q.2.val - q.1.val else 0)
    (∃ S : Finset Key,
      S ⊆ collisionOppositeKeys σ b
        (collisionPositionKeys σ (residueCollisionPositions (h := h) (fun j => (σ j).2))) ∧
      S.card = Nat.ceil (θ * (k : ℝ)) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ Nat.ceil (θ * (k : ℝ))) ∨
    Nat.ceil ((γ - θ) * (k : ℝ)) ≤ (SparsePerturbation.oppositeKeys σ b).card := by
  dsimp only
  have hres : ∀ i j, (σ i).2 = (σ j).2 →
      i.val % (Finset.univ.gcd (fun q : Fin k × Fin k =>
        if q.1.val ≤ q.2.val ∧ (rawKey q.1).1 = (rawKey q.2).1
        then q.2.val - q.1.val else 0)) =
      j.val % (Finset.univ.gcd (fun q : Fin k × Fin k =>
        if q.1.val ≤ q.2.val ∧ (rawKey q.1).1 = (rawKey q.2).1
        then q.2.val - q.1.val else 0)) := by
    intro i j heq
    exact pair_key_gcd_residue rawKey i j (hraw i j heq)
  exact rich_flip_certificate_or_residue_return_of_richness
    p hp hp1 σ b hmult hres γ θ hθ0 hθγ hrich

/-- Richness in `γk` opposite positions supplies the two rounded thresholds
`ceil(θk)` and `ceil((γ-θ)k)` used by the repeated-key split. -/
theorem rich_flip_certificate_or_repeated_keys_of_richness
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool)
    (hmult : ∀ a, (Finset.univ.filter (fun j => (σ j).2 = a)).card ≤ 2)
    (γ θ : ℝ) (hθ0 : 0 ≤ θ) (hθγ : θ ≤ γ)
    (hrich : γ * (k : ℝ) ≤ (SparsePerturbation.oppositePositions σ b).card) :
    (∃ S : Finset Key,
      S ⊆ collisionOppositeKeys σ b (repeatedSignatureKeys σ) ∧
      S.card = Nat.ceil (θ * (k : ℝ)) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
        (SparsePerturbation.targetEvent σ b) ≤ p ^ Nat.ceil (θ * (k : ℝ))) ∨
    Nat.ceil ((γ - θ) * (k : ℝ)) ≤
      (SparsePerturbation.oppositeKeys σ b).card := by
  have hy : 0 ≤ (γ - θ) * (k : ℝ) := by positivity
  have hceilSum := nat_ceil_add_le_ceil_add_one
    (θ * (k : ℝ)) ((γ - θ) * (k : ℝ)) (by positivity) hy
  have hsum : θ * (k : ℝ) + (γ - θ) * (k : ℝ) = γ * (k : ℝ) := by ring
  have hceilRich : Nat.ceil (γ * (k : ℝ)) ≤
      (SparsePerturbation.oppositePositions σ b).card := by
    have h := Nat.ceil_mono hrich
    simpa using h
  have hthreshold : Nat.ceil (θ * (k : ℝ)) + Nat.ceil ((γ - θ) * (k : ℝ)) ≤
      (SparsePerturbation.oppositePositions σ b).card + 1 := by
    calc
      _ ≤ Nat.ceil (θ * (k : ℝ) + (γ - θ) * (k : ℝ)) + 1 := hceilSum
      _ = Nat.ceil (γ * (k : ℝ)) + 1 := by rw [hsum]
      _ ≤ _ := Nat.add_le_add_right hceilRich 1
  exact rich_flip_certificate_or_repeated_keys p hp hp1 σ b hmult
    hthreshold

/-- Any prescribed set of `A` keys that must be flipped on a target event
immediately gives the certificate probability bound `p^A`. -/
theorem target_probability_le_of_forced_keys
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (σ : SparsePerturbation.Signature Key k) (b : Bool) (S : Finset Key)
    (hforced : S ⊆ SparsePerturbation.oppositeKeys σ b)
    (hsize : A ≤ S.card) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (SparsePerturbation.targetEvent σ b) ≤ p ^ A := by
  have hsubcard : S.card ≤ (SparsePerturbation.oppositeKeys σ b).card :=
    Finset.card_le_card hforced
  have hpow1 : p ^ (SparsePerturbation.oppositeKeys σ b).card ≤ p ^ S.card :=
    pow_le_pow_of_le_one hp hp1 hsubcard
  have hpow2 : p ^ S.card ≤ p ^ A := pow_le_pow_of_le_one hp hp1 hsize
  exact (SparsePerturbation.target_probability_le_flip_pow hp hp1 σ b).trans
    (hpow1.trans hpow2)

/-- Aggregate rich signatures through a bounded family of distinct forced-key
certificates. Signatures not assigned a certificate are paid for individually
by their `B` distinct opposite keys. This formalizes the event-cover step: a
certificate's cylinder is shared across all signatures using those keys. -/
theorem rich_signature_union_bound_of_certificates
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    (signatures fallback : Finset (SparsePerturbation.Signature Key k))
    (certificates : Finset (Finset Key))
    (hcertificateSize : ∀ S ∈ certificates, S.card = A)
    (hcertificateCover : ∀ σ ∈ signatures, σ ∉ fallback →
      ∃ S ∈ certificates, S ⊆ SparsePerturbation.oppositeKeys σ b)
    (hfallbackFlips : ∀ σ ∈ fallback,
      B ≤ (SparsePerturbation.oppositeKeys σ b).card) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      ((certificates.biUnion fun S =>
          FiniteProbability.cylinder S (fun _ => true)) ∪
        (fallback.biUnion fun σ => SparsePerturbation.targetEvent σ b)) ≤
      (certificates.card : ℝ) * p ^ A + (fallback.card : ℝ) * p ^ B := by
  classical
  let certEvents := certificates.biUnion fun S : Finset Key =>
    FiniteProbability.cylinder S (fun _ => true)
  let fallbackEvents := fallback.biUnion fun σ : SparsePerturbation.Signature Key k =>
    SparsePerturbation.targetEvent σ b
  let allEvents := signatures.biUnion fun σ : SparsePerturbation.Signature Key k =>
    SparsePerturbation.targetEvent σ b
  have hcover : allEvents ⊆ certEvents ∪ fallbackEvents := by
    intro ω hω
    obtain ⟨σ, hσ, hωσ⟩ := Finset.mem_biUnion.mp hω
    by_cases hfb : σ ∈ fallback
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, hfb, hωσ⟩)
    · obtain ⟨S, hS, hSopp⟩ := hcertificateCover σ hσ hfb
      apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨S, hS, ?_⟩
      apply (FiniteProbability.mem_cylinder S (fun _ => true) ω).2
      intro a ha
      have hforced := SparsePerturbation.targetEvent_subset_opposite_cylinder σ b hωσ
      exact (Finset.mem_filter.mp hforced).2 a (hSopp ha)
  have hw := FiniteProbability.bernoulliWeight_nonneg (Key := Key) hp (by linarith)
  have hcertprob : FiniteProbability.prob (FiniteProbability.bernoulliWeight p) certEvents ≤
      (certificates.card : ℝ) * p ^ A := by
    calc
      _ ≤ ∑ S ∈ certificates,
          FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
            (FiniteProbability.cylinder S (fun _ => true)) :=
        FiniteProbability.prob_biUnion_le hw certificates _
      _ ≤ ∑ _S ∈ certificates, p ^ A := by
        apply Finset.sum_le_sum
        intro S hS
        rw [FiniteProbability.prob_bernoulli_cylinder]
        simp [hcertificateSize S hS]
      _ = _ := by simp [mul_comm]
  have hfallbackprob : FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      fallbackEvents ≤ (fallback.card : ℝ) * p ^ B := by
    calc
      _ ≤ ∑ σ ∈ fallback,
          FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
            (SparsePerturbation.targetEvent σ b) :=
        FiniteProbability.prob_biUnion_le hw fallback _
      _ ≤ ∑ _σ ∈ fallback, p ^ B := by
        apply Finset.sum_le_sum
        intro σ hσ
        exact target_probability_le_of_forced_keys p hp hp1 σ b
          (SparsePerturbation.oppositeKeys σ b) Finset.Subset.rfl (hfallbackFlips σ hσ)
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ FiniteProbability.prob (FiniteProbability.bernoulliWeight p) certEvents +
        FiniteProbability.prob (FiniteProbability.bernoulliWeight p) fallbackEvents := by
      rw [show certEvents ∪ fallbackEvents =
        (certificates.biUnion fun S => FiniteProbability.cylinder S (fun _ => true)) ∪
          (fallback.biUnion fun σ => SparsePerturbation.targetEvent σ b) by rfl]
      exact FiniteProbability.prob_union_le hw certEvents fallbackEvents
    _ ≤ (certificates.card : ℝ) * p ^ A + (fallback.card : ℝ) * p ^ B :=
      add_le_add hcertprob hfallbackprob

/-- Apply the distinct-certificate union bound to a family already split
pointwise into an `A`-key certificate or `B` distinct flips. The fallback set
is exactly the signatures in the latter branch. -/
theorem rich_signature_union_bound_from_split
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    (signatures : Finset (SparsePerturbation.Signature Key k))
    (certificates : Finset (Finset Key))
    (hcertificateSize : ∀ S ∈ certificates, S.card = A)
    (hsplit : ∀ σ ∈ signatures,
      (∃ S ∈ certificates, S ⊆ SparsePerturbation.oppositeKeys σ b ∧ S.card = A) ∨
        B ≤ (SparsePerturbation.oppositeKeys σ b).card) :
    let fallback := signatures.filter fun σ =>
      B ≤ (SparsePerturbation.oppositeKeys σ b).card
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      ((certificates.biUnion fun S =>
          FiniteProbability.cylinder S (fun _ => true)) ∪
        (fallback.biUnion fun σ => SparsePerturbation.targetEvent σ b)) ≤
      (certificates.card : ℝ) * p ^ A + (fallback.card : ℝ) * p ^ B := by
  dsimp only
  let fallback := signatures.filter fun σ =>
    B ≤ (SparsePerturbation.oppositeKeys σ b).card
  have hcert : ∀ σ ∈ signatures, σ ∉ fallback →
      ∃ S ∈ certificates, S ⊆ SparsePerturbation.oppositeKeys σ b := by
    intro σ hσ hnot
    rcases hsplit σ hσ with ⟨S, hS, hsub, hsize⟩ | hB
    · exact ⟨S, hS, hsub⟩
    · exact (hnot (Finset.mem_filter.mpr ⟨hσ, hB⟩)).elim
  have hfb : ∀ σ ∈ fallback,
      B ≤ (SparsePerturbation.oppositeKeys σ b).card := by
    intro σ hσ
    exact (Finset.mem_filter.mp hσ).2
  exact rich_signature_union_bound_of_certificates p hp hp1 b signatures fallback
    certificates hcertificateSize hcert hfb

end OAI.QuantitativeVanDerWaerden


