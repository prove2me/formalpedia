-- Prove2me | Definitions.hex_ae.hex_1f.Def_VSubmissionRecordHighLightAggregate
-- name    : VSubmissionRecordHighLightAggregate
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:04:07.973809+00:00
-- url     : https://prove2.me/theorems/ae1f5ff2-4ef1-5b01-bee6-15b337bdb5cb
-- title:
--   Van der Waerden module Submission.Record.HighLightAggregate
-- statement:
--   Module `Submission.Record.HighLightAggregate` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_2b.hex_91.Def_VSubmissionRecordShortPeriodEvents
import Definitions.hex_31.hex_ee.Def_VSubmissionRecordQuadraticBandCounting
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

/-- Count anchored short-return signatures after adjoining their return gap.
The third component is needed to index the run-code alphabet, but it costs
only the short-period horizon factor. This is the cardinality input for the
low-light descriptor union, whose descriptor entropy replaces full-word
counting. -/
theorem anchored_shortWordKeyGap_signatures_card_le
    (mesh : AdaptiveMesh) {n M D k h₀ : ℕ} (hn : 0 < n)
    (β : FullLabel D (Fin n) mesh.Label)
    {I Key : Type*} [Fintype I] [DecidableEq I] [Fintype Key] [DecidableEq Key]
    [DecidableEq (Fin k → FullLabel D (Fin n) mesh.Label)] [DecidableEq (Fin k → Key)]
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label)
    (keys : I → Fin k → Key) (period : I → Fin (h₀ + 1))
    (keyWords : Finset (Fin k → Key))
    (hkeys : ∀ i, keys i ∈ keyWords)
    (hword : ∀ i, ∃ (q lam j : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label),
      0 < q ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j (period i).val) ∧
      word i = (fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d)) ∧
      (∃ anchor : Fin k,
        literalFullLabel mesh q D lam n hn (a + anchor.val • d) = β)) :
    ∃ labelWords : Finset (Fin k → FullLabel D (Fin n) mesh.Label),
      labelWords.card ≤ (h₀ + 1) * h₀ ^ D * k *
        ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) ∧
      (Finset.univ.image fun i => ((word i, keys i), period i)).card ≤
        labelWords.card * keyWords.card * (h₀ + 1) := by
  classical
  obtain ⟨labelWords, hlabelCard, hcover⟩ :=
    ShortPeriodIncidence.short_words_through mesh n M D k h₀ hn β
  refine ⟨labelWords, hlabelCard, ?_⟩
  let signatures := Finset.univ.image fun i => ((word i, keys i), period i)
  have hsub : signatures ⊆ (labelWords.product keyWords).product Finset.univ := by
    intro sig hsig
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hsig
    obtain ⟨q, lam, j, a, d, βheavy, hq, ⟨R⟩, hw, hanchor⟩ := hword i
    have hwordmem : word i ∈ labelWords := by
      rw [hw]
      exact hcover hq (by omega) R hanchor
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hwordmem, hkeys i⟩,
      Finset.mem_univ _⟩
  calc
    (Finset.univ.image fun i => ((word i, keys i), period i)).card ≤
        ((labelWords.product keyWords).product Finset.univ).card :=
      Finset.card_le_card hsub
    _ = labelWords.card * keyWords.card * (h₀ + 1) := by simp [Nat.mul_assoc]

/-- Aggregate low-light run-code events for anchored return words. The
label-word and perturbation-key families are counted separately; adjoining the
return gap costs only `(h₀+1)`. The remaining exponential factor is the
single-progression low-light descriptor tail. -/
theorem anchored_short_lowLight_runCode_union_bound
    (mesh : AdaptiveMesh) {n M Ms D k h₀ : ℕ} (hn : 0 < n)
    (β : FullLabel D (Fin n) mesh.Label)
    {I Key : Type*} [Fintype I] [DecidableEq I] [Fintype Key] [DecidableEq Key]
    [DecidableEq (Fin k → FullLabel D (Fin n) mesh.Label)] [DecidableEq (Fin k → Key)]
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label)
    (keys : I → Fin k → Key) (period : I → Fin (h₀ + 1))
    (keyWords : Finset (Fin k → Key))
    (hkeys : ∀ i, keys i ∈ keyWords)
    (hword : ∀ i, ∃ (q lam j : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label),
      0 < q ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j (period i).val) ∧
      word i = (fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d)) ∧
      (∃ anchor : Fin k,
        literalFullLabel mesh q D lam n hn (a + anchor.val • d) = β))
    (hmult : ∀ i t, (Finset.univ.filter fun z => keys i z = t).card ≤ 2)
    (hlow : ∀ i, (lightPositions (word i) Ms).card < (k : ℝ) / 2)
    (target : Bool) (pflip : ℝ) (hp : 0 ≤ pflip) (hpHalf : pflip ≤ 1 / 2) :
    ∃ labelWords : Finset (Fin k → FullLabel D (Fin n) mesh.Label),
      labelWords.card ≤ (h₀ + 1) * h₀ ^ D * k *
        ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) ∧
      (Finset.univ.image fun i => ((word i, keys i), period i)).card ≤
        labelWords.card * keyWords.card * (h₀ + 1) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip)
        ((Finset.univ.image fun i => ((word i, keys i), period i)).biUnion
          fun sig => runCodeCoveredFlipFamily (h := sig.2.val) (k := k) (M := Ms)
            sig.1.1 sig.1.2 (heavySupport sig.1.1 Ms) target) ≤
        ((labelWords.card * keyWords.card * (h₀ + 1) : ℕ) : ℝ) *
          ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4) := by
  classical
  obtain ⟨labelWords, hlabelCard, hsignatureCard⟩ :=
    anchored_shortWordKeyGap_signatures_card_le mesh hn β word keys period keyWords hkeys hword
  refine ⟨labelWords, hlabelCard, hsignatureCard, ?_⟩
  let signatures := Finset.univ.image fun i => ((word i, keys i), period i)
  let event (sig : ((Fin k → FullLabel D (Fin n) mesh.Label) × (Fin k → Key)) × Fin (h₀ + 1)) :=
    runCodeCoveredFlipFamily (h := sig.2.val) (k := k) (M := Ms)
      sig.1.1 sig.1.2 (heavySupport sig.1.1 Ms) target
  have hterms : ∀ sig ∈ signatures,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip) (event sig) ≤
        ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4) := by
    intro sig hsig
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hsig
    have hsingle := low_light_runCode_family_probability_le
      (h := (period i).val) (M := Ms) (word i) (keys i) (hmult i)
      target pflip hp hpHalf (hlow i)
    have hbase : 2 * (period i).val * k * k + 1 ≤ 2 * h₀ * k * k + 1 := by
      have hpval : (period i).val ≤ h₀ := by omega
      calc
        2 * (period i).val * k * k + 1 = (period i).val * (2 * k * k) + 1 := by ring
        _ ≤ h₀ * (2 * k * k) + 1 := Nat.add_le_add_right
          (Nat.mul_le_mul_right (2 * k * k) hpval) 1
        _ = 2 * h₀ * k * k + 1 := by ring
    have hpow : ((2 * (period i).val * k * k + 1 : ℕ) : ℝ) ^ Ms ≤
        ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms := by
      exact_mod_cast (Nat.pow_le_pow_left hbase Ms)
    have hexp : 0 ≤ Real.exp (-pflip * (k : ℝ) / 4) := (Real.exp_pos _).le
    calc
      _ ≤ ((2 * (period i).val * k * k + 1 : ℕ) : ℝ) ^ Ms *
          Real.exp (-pflip * (k : ℝ) / 4) := by simpa [event] using hsingle
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow hexp
  have hunion := FiniteProbability.prob_biUnion_le
    (FiniteProbability.bernoulliWeight_nonneg hp (by linarith)) signatures event
  have hsum := Finset.sum_le_sum fun sig hsig => hterms sig hsig
  have hcount : (signatures.card : ℝ) ≤
      ((labelWords.card * keyWords.card * (h₀ + 1) : ℕ) : ℝ) := by
    dsimp [signatures] at hsignatureCard ⊢
    exact_mod_cast hsignatureCard
  have hfactor : 0 ≤
      ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4) := by positivity
  calc
    _ ≤ ∑ sig ∈ signatures,
        FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip) (event sig) := hunion
    _ ≤ ∑ _sig ∈ signatures,
        ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4) := hsum
    _ = (signatures.card : ℝ) *
        (((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4)) := by simp
    _ ≤ ((labelWords.card * keyWords.card * (h₀ + 1) : ℕ) : ℝ) *
        (((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_right hcount hfactor
    _ = _ := by ring

/-- A union bound over all anchors, with each progression indexed by one
anchor label. The local anchored incidence estimate is uniform, so the only
additional cost is the finite number of possible anchor labels. -/
theorem allAnchors_short_lowLight_runCode_union_bound
    (mesh : AdaptiveMesh) {n M Ms D k h₀ : ℕ} (hn : 0 < n)
    {Anchor I Key : Type*} [Fintype Anchor] [DecidableEq Anchor]
      [Fintype I] [DecidableEq I] [Fintype Key] [DecidableEq Key]
    [DecidableEq (Fin k → FullLabel D (Fin n) mesh.Label)] [DecidableEq (Fin k → Key)]
    (anchor : I → Anchor)
    (anchorLabel : Anchor → FullLabel D (Fin n) mesh.Label)
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label)
    (keys : I → Fin k → Key) (period : I → Fin (h₀ + 1))
    (keyWords : Finset (Fin k → Key))
    (hkeys : ∀ i, keys i ∈ keyWords)
    (hword : ∀ i, ∃ (q lam j : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label),
      0 < q ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j (period i).val) ∧
      word i = (fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d)) ∧
      (∃ pos : Fin k,
        literalFullLabel mesh q D lam n hn (a + pos.val • d) = anchorLabel (anchor i)))
    (hmult : ∀ i t, (Finset.univ.filter fun z => keys i z = t).card ≤ 2)
    (hlow : ∀ i, (lightPositions (word i) Ms).card < (k : ℝ) / 2)
    (target : Bool) (pflip : ℝ) (hp : 0 ≤ pflip) (hpHalf : pflip ≤ 1 / 2) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip)
      (Finset.univ.biUnion fun b : Anchor =>
        (Finset.univ.image fun i : {i : I // anchor i = b} =>
          ((word i.val, keys i.val), period i.val)).biUnion
          fun sig => runCodeCoveredFlipFamily (h := sig.2.val) (k := k) (M := Ms)
            sig.1.1 sig.1.2 (heavySupport sig.1.1 Ms) target) ≤
      ((Fintype.card Anchor * ((h₀ + 1) * h₀ ^ D * k *
        ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D)) *
        keyWords.card * (h₀ + 1) : ℕ) : ℝ) *
        ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4) := by
  classical
  let localEvents (b : Anchor) :=
    (Finset.univ.image fun i : {i : I // anchor i = b} =>
      ((word i.val, keys i.val), period i.val)).biUnion
      fun sig => runCodeCoveredFlipFamily (h := sig.2.val) (k := k) (M := Ms)
        sig.1.1 sig.1.2 (heavySupport sig.1.1 Ms) target
  have hlocal : ∀ b : Anchor,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip) (localEvents b) ≤
        (((h₀ + 1) * h₀ ^ D * k *
          ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) *
          keyWords.card * (h₀ + 1) : ℕ) : ℝ) *
          ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4) := by
    intro b
    let J := {i : I // anchor i = b}
    let wj : J → Fin k → FullLabel D (Fin n) mesh.Label := fun i => word i.val
    let kj : J → Fin k → Key := fun i => keys i.val
    let pj : J → Fin (h₀ + 1) := fun i => period i.val
    have hkj : ∀ i, kj i ∈ keyWords := fun i => hkeys i.val
    have hwj : ∀ i : J, ∃ (q lam j : ℕ) (a d : CyclicGroup q D)
        (βheavy : FullLabel D (Fin n) mesh.Label),
        0 < q ∧
        Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j (pj i).val) ∧
        wj i = (fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d)) ∧
        (∃ pos : Fin k,
          literalFullLabel mesh q D lam n hn (a + pos.val • d) = anchorLabel b) := by
      intro i
      obtain ⟨q, lam, j, a, d, βheavy, hq, hR, hw, ⟨pos, hpos⟩⟩ := hword i.val
      refine ⟨q, lam, j, a, d, βheavy, hq, ?_, ?_, ?_⟩
      · simpa only [pj] using hR
      · simp [wj, hw]
      · exact ⟨pos, by simpa [i.property] using hpos⟩
    have hmj : ∀ i t, (Finset.univ.filter fun z => kj i z = t).card ≤ 2 :=
      fun i t => hmult i.val t
    have hlj : ∀ i, (lightPositions (wj i) Ms).card < (k : ℝ) / 2 :=
      fun i => hlow i.val
    obtain ⟨L, hL, hsig, hprob⟩ := anchored_short_lowLight_runCode_union_bound
      mesh hn (anchorLabel b) wj kj pj keyWords hkj hwj hmj hlj target pflip hp hpHalf
    have hLcast : (L.card : ℝ) ≤
        (((h₀ + 1) * h₀ ^ D * k *
          ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) := by
      exact_mod_cast hL
    have hbound : (L.card : ℝ) * (keyWords.card : ℝ) * (h₀ + 1 : ℝ) ≤
        (((h₀ + 1) * h₀ ^ D * k *
          ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) *
          keyWords.card * (h₀ + 1) : ℕ) : ℝ) := by
      have hkey : (keyWords.card : ℝ) ≥ 0 := Nat.cast_nonneg _
      have hgap : (h₀ + 1 : ℝ) ≥ 0 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hLcast (mul_nonneg hkey hgap)
      have hcast : (((h₀ + 1) * h₀ ^ D * k *
          ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) : ℕ) : ℝ) *
          (keyWords.card : ℝ) * (h₀ + 1 : ℝ) =
        (((h₀ + 1) * h₀ ^ D * k *
          ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) *
          keyWords.card * (h₀ + 1) : ℕ) : ℝ) := by norm_cast
      nlinarith
    have htail : 0 ≤ ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms *
        Real.exp (-pflip * (k : ℝ) / 4) := by positivity
    have hprob' : FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip)
        (localEvents b) ≤ ((L.card * keyWords.card * (h₀ + 1) : ℕ) : ℝ) *
          ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms *
            Real.exp (-pflip * (k : ℝ) / 4) := by
      simpa [localEvents, J, wj, kj, pj, mul_assoc] using hprob
    calc
      _ ≤ ((L.card * keyWords.card * (h₀ + 1) : ℕ) : ℝ) *
          (((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4)) := by
        simpa [mul_assoc] using hprob'
      _ = ((L.card : ℝ) * (keyWords.card : ℝ) * (h₀ + 1 : ℝ)) *
          (((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4)) := by norm_cast
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound htail
      _ = _ := by ring
  have hunion := FiniteProbability.prob_biUnion_le
    (FiniteProbability.bernoulliWeight_nonneg hp (by linarith)) Finset.univ localEvents
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun b hb => hlocal b
  have hfactor : 0 ≤ (((h₀ + 1) * h₀ ^ D * k *
      ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) *
      keyWords.card * (h₀ + 1) : ℕ) : ℝ) *
        ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4) := by positivity
  calc
    _ ≤ ∑ b ∈ Finset.univ,
        FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip) (localEvents b) := by
      simpa [localEvents] using hunion
    _ ≤ ∑ _b ∈ Finset.univ,
        (((h₀ + 1) * h₀ ^ D * k *
          ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) *
          keyWords.card * (h₀ + 1) : ℕ) : ℝ) *
          ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4) := hsum
    _ = (Fintype.card Anchor : ℝ) *
        ((((h₀ + 1) * h₀ ^ D * k *
          ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) *
          keyWords.card * (h₀ + 1) : ℕ) : ℝ) *
          ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ^ Ms * Real.exp (-pflip * (k : ℝ) / 4)) := by simp
    _ = _ := by
      push_cast
      ring

/-- Entropy absorption of the low-light union over every anchor. Its scalar
margin includes the anchor count, anchored incidence count, key-word count,
and all run descriptors. -/
theorem allAnchors_short_lowLight_runCode_exp_bound
    (mesh : AdaptiveMesh) {n M Ms D k h₀ : ℕ} (hn : 0 < n)
    {Anchor I Key : Type*} [Fintype Anchor] [DecidableEq Anchor]
      [Fintype I] [DecidableEq I] [Fintype Key] [DecidableEq Key]
    [DecidableEq (Fin k → FullLabel D (Fin n) mesh.Label)] [DecidableEq (Fin k → Key)]
    (anchor : I → Anchor)
    (anchorLabel : Anchor → FullLabel D (Fin n) mesh.Label)
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label)
    (keys : I → Fin k → Key) (period : I → Fin (h₀ + 1))
    (keyWords : Finset (Fin k → Key))
    (hkeys : ∀ i, keys i ∈ keyWords)
    (hword : ∀ i, ∃ (q lam j : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label),
      0 < q ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j (period i).val) ∧
      word i = (fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d)) ∧
      (∃ pos : Fin k,
        literalFullLabel mesh q D lam n hn (a + pos.val • d) = anchorLabel (anchor i)))
    (hmult : ∀ i t, (Finset.univ.filter fun z => keys i z = t).card ≤ 2)
    (hlow : ∀ i, (lightPositions (word i) Ms).card < (k : ℝ) / 2)
    (target : Bool) (pflip : ℝ) (hp : 0 ≤ pflip) (hpHalf : pflip ≤ 1 / 2)
    (hN : 0 < Fintype.card Anchor * ((h₀ + 1) * h₀ ^ D * k *
      ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D)) *
      keyWords.card * (h₀ + 1))
    (hmargin : Real.log ((Fintype.card Anchor * ((h₀ + 1) * h₀ ^ D * k *
      ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D)) *
      keyWords.card * (h₀ + 1) : ℕ) : ℝ) +
      (Ms : ℝ) * Real.log ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ≤ pflip * k / 8) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip)
      (Finset.univ.biUnion fun b : Anchor =>
        (Finset.univ.image fun i : {i : I // anchor i = b} =>
          ((word i.val, keys i.val), period i.val)).biUnion
          fun sig => runCodeCoveredFlipFamily (h := sig.2.val) (k := k) (M := Ms)
            sig.1.1 sig.1.2 (heavySupport sig.1.1 Ms) target) ≤
      Real.exp (-pflip * k / 8) := by
  have hprob := allAnchors_short_lowLight_runCode_union_bound mesh hn anchor anchorLabel
    word keys period keyWords hkeys hword hmult hlow target pflip hp hpHalf
  have habsorb := runCode_total_entropy_absorb
    (Fintype.card Anchor * ((h₀ + 1) * h₀ ^ D * k *
      ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D)) *
      keyWords.card * (h₀ + 1)) h₀ k Ms pflip hN hmargin
  exact hprob.trans (by simpa using habsorb)

/-- Entropy absorption of the anchored low-light descriptor union. The
caller supplies the scalar entropy margin at the explicit anchored-incidence
cap; the theorem then combines the aggregate counting bound with the standard
run-code exponential-tail lemma. -/
theorem anchored_short_lowLight_runCode_exp_bound
    (mesh : AdaptiveMesh) {n M Ms D k h₀ : ℕ} (hn : 0 < n)
    (β : FullLabel D (Fin n) mesh.Label)
    {I Key : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype Key] [DecidableEq Key]
    [DecidableEq (Fin k → FullLabel D (Fin n) mesh.Label)] [DecidableEq (Fin k → Key)]
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label)
    (keys : I → Fin k → Key) (period : I → Fin (h₀ + 1))
    (keyWords : Finset (Fin k → Key))
    (hkeys : ∀ i, keys i ∈ keyWords)
    (hword : ∀ i, ∃ (q lam j : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label),
      0 < q ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j (period i).val) ∧
      word i = (fun z : Fin k => literalFullLabel mesh q D lam n hn (a + z.val • d)) ∧
      (∃ anchor : Fin k,
        literalFullLabel mesh q D lam n hn (a + anchor.val • d) = β))
    (hmult : ∀ i t, (Finset.univ.filter fun z => keys i z = t).card ≤ 2)
    (hlow : ∀ i, (lightPositions (word i) Ms).card < (k : ℝ) / 2)
    (target : Bool) (pflip : ℝ) (hp : 0 ≤ pflip) (hpHalf : pflip ≤ 1 / 2)
    (hmargin : Real.log (((((h₀ + 1) * h₀ ^ D * k *
      ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D)) *
      keyWords.card * (h₀ + 1) : ℕ) : ℝ)) +
      (Ms : ℝ) * Real.log ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ≤ pflip * k / 8) :
    ∃ labelWords : Finset (Fin k → FullLabel D (Fin n) mesh.Label),
      labelWords.card ≤ (h₀ + 1) * h₀ ^ D * k *
        ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip)
        ((Finset.univ.image fun i => ((word i, keys i), period i)).biUnion
          fun sig => runCodeCoveredFlipFamily (h := sig.2.val) (k := k) (M := Ms)
            sig.1.1 sig.1.2 (heavySupport sig.1.1 Ms) target) ≤
        Real.exp (-pflip * k / 8) := by
  obtain ⟨labelWords, hlabelCard, hsignatureCard, hprob⟩ :=
    anchored_short_lowLight_runCode_union_bound mesh hn β word keys period keyWords
      hkeys hword hmult hlow target pflip hp hpHalf
  have hi : ∀ i, keys i ∈ keyWords := hkeys
  have hNpos : 0 < labelWords.card * keyWords.card * (h₀ + 1) := by
    have hsigPos : 0 < (Finset.univ.image fun i => ((word i, keys i), period i)).card := by
      obtain ⟨i⟩ := ‹Nonempty I›
      exact Finset.card_pos.mpr ⟨((word i, keys i), period i), Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, rfl⟩⟩
    exact lt_of_lt_of_le hsigPos hsignatureCard
  let N : ℕ := labelWords.card * keyWords.card * (h₀ + 1)
  let Ncap : ℕ := (h₀ + 1) * h₀ ^ D * k *
    ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) *
      keyWords.card * (h₀ + 1)
  have hNpos' : 0 < N := by dsimp [N]; exact hNpos
  have hNle : N ≤ Ncap := by
    dsimp [N, Ncap]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlabelCard)
  have hNcapPos : 0 < Ncap := by omega
  have hNlog : Real.log (N : ℝ) ≤ Real.log (Ncap : ℝ) := by
    apply Real.log_le_log (by exact_mod_cast hNpos') (by exact_mod_cast hNle)
  have hfullMargin : Real.log (N : ℝ) + (Ms : ℝ) *
      Real.log ((2 * h₀ * k * k + 1 : ℕ) : ℝ) ≤ pflip * k / 8 := by
    calc
      _ ≤ Real.log (Ncap : ℝ) + (Ms : ℝ) *
          Real.log ((2 * h₀ * k * k + 1 : ℕ) : ℝ) := by linarith [hNlog]
      _ ≤ pflip * k / 8 := by simpa [Ncap] using hmargin
  have habsorb := runCode_total_entropy_absorb N h₀ k Ms pflip hNpos' hfullMargin
  refine ⟨labelWords, hlabelCard, ?_⟩
  have hprob' := hprob
  dsimp [N] at habsorb
  exact hprob.trans (by simpa [N] using habsorb)

/-- A base word with at least a one-percent frequency of each Boolean color
has at least `k/400` distinct opposite keys when every key is used at most
twice. This estimate is independent of short-return eligibility. -/
theorem rich_word_oppositeKeys_card_ge_div_four_hundred
    {Label Key : Type*} [Fintype Key] [DecidableEq Key] {k : ℕ}
    (word : Fin k → Label) (key : Fin k → Key) (color : Label → Bool)
    (hmult : ∀ a, (Finset.univ.filter fun j => key j = a).card ≤ 2)
    (hrich : ∀ b : Bool, k ≤ 100 *
      (Finset.univ.filter fun j => color (word j) = b).card)
    (target : Bool) :
    k / 400 ≤ (SparsePerturbation.oppositeKeys
      (fun i => (color (word i), key i)) target).card := by
  classical
  let J := Finset.univ.filter fun j : Fin k => color (word j) ≠ target
  have hpos : k ≤ 100 * J.card := by
    cases target with
    | false => simpa [J] using hrich true
    | true => simpa [J] using hrich false
  let σ : SparsePerturbation.Signature Key k := fun i => (color (word i), key i)
  have hmult4 : ∀ a, (Finset.univ.filter fun j : Fin k => (σ j).2 = a).card ≤ 4 := by
    intro a
    have hEq : (Finset.univ.filter fun j : Fin k => (σ j).2 = a) =
        Finset.univ.filter fun j : Fin k => key j = a := by
      ext j
      rfl
    rw [hEq]
    exact (hmult a).trans (by omega)
  have hcard := SparsePerturbation.card_le_four_mul_card_image σ hmult4 J
  have himage : J.image (fun j => (σ j).2) =
      SparsePerturbation.oppositeKeys σ target := by
    ext a
    simp [SparsePerturbation.oppositeKeys, SparsePerturbation.oppositePositions,
      J, σ, Finset.mem_image]
  rw [himage] at hcard
  have hnat : k ≤ 400 *
      (SparsePerturbation.oppositeKeys σ target).card := by
    omega
  have hmod := Nat.mod_lt k (by omega : 0 < 400)
  have hresult : k / 400 ≤
      (SparsePerturbation.oppositeKeys σ target).card := by omega
  simpa [σ] using hresult

/-- Union bound for all progressions whose original bit word has both
colors with frequency at least `k/100`. Unlike the high-light family, this
bound needs no short-word certificate: the one-percent richness and the
multiplicity-two key cap give `k/400` independent flips. -/
theorem rich_wordFamily_signature_union_bound
    {Label Key : Type*} [Fintype Key] [DecidableEq Key]
    {k : ℕ} [DecidableEq (Fin k → Label)] [DecidableEq (Fin k → Key)]
    (wordFamily : Finset (Fin k → Label)) (keyWords : Finset (Fin k → Key))
    (color : Label → Bool)
    (hmult : ∀ key ∈ keyWords, ∀ a,
      (Finset.univ.filter fun j : Fin k => key j = a).card ≤ 2)
    (hrich : ∀ word ∈ wordFamily, ∀ b : Bool,
      k ≤ 100 * (Finset.univ.filter fun j : Fin k => color (word j) = b).card)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (((((wordFamily.product keyWords).image
        (fun wk j => (color (wk.1 j), wk.2 j))).product Finset.univ).biUnion
          fun sb => SparsePerturbation.targetEvent sb.1 sb.2)) ≤
      2 * ((wordFamily.card * keyWords.card : ℕ) : ℝ) * p ^ (k / 400) := by
  classical
  let signatures : Finset (SparsePerturbation.Signature Key k) :=
    (wordFamily.product keyWords).image (fun wk j => (color (wk.1 j), wk.2 j))
  have hsupport : ∀ σ ∈ signatures, ∀ b,
      k / 400 ≤ (SparsePerturbation.oppositeKeys σ b).card := by
    intro σ hσ b
    obtain ⟨wk, hwk, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨hw, hk⟩ := Finset.mem_product.mp hwk
    exact rich_word_oppositeKeys_card_ge_div_four_hundred
      wk.1 wk.2 color (hmult wk.2 hk) (hrich wk.1 hw) b
  have hprob := high_light_signature_family_probability_le signatures p hp hp1 hsupport
  have hcard : (signatures.card : ℝ) ≤
      ((wordFamily.card * keyWords.card : ℕ) : ℝ) := by
    dsimp [signatures]
    exact_mod_cast Finset.card_image_le.trans (by simp)
  have hpow : 0 ≤ p ^ (k / 400) := pow_nonneg hp _
  change FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
    ((signatures.product Finset.univ).biUnion
      fun sb => SparsePerturbation.targetEvent sb.1 sb.2) ≤ _
  calc
    _ ≤ 2 * (signatures.card : ℝ) * p ^ (k / 400) := hprob
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard (by norm_num)) hpow

/-- Rich-signature events can be covered by cylinders indexed by distinct
fixed-key certificates. Certificates are shared across all outer words using
the same key word: for each key word, use its `A`-subsets of distinct keys.
This deliberately leaves the certificate-family cardinality explicit so a
geometric count can be supplied independently. -/
theorem rich_wordFamily_shared_certificate_union_bound
    {Label Key : Type*} [Fintype Key] [DecidableEq Key]
    {k A : ℕ} [DecidableEq (Fin k → Label)] [DecidableEq (Fin k → Key)]
    (wordFamily : Finset (Fin k → Label)) (keyWords : Finset (Fin k → Key))
    (color : Label → Bool)
    (hA : ∀ word ∈ wordFamily, ∀ key ∈ keyWords, ∀ b,
      A ≤ (SparsePerturbation.oppositeKeys
        (fun i => (color (word i), key i)) b).card)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    let certificates : Finset (Finset Key) := keyWords.biUnion fun key =>
      (Finset.univ.image key).powersetCard A
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (((((wordFamily.product keyWords).image
        (fun wk i => (color (wk.1 i), wk.2 i))).product Finset.univ).biUnion
          fun sb => SparsePerturbation.targetEvent sb.1 sb.2)) ≤
      (certificates.card : ℝ) * p ^ A := by
  classical
  dsimp only
  let signatures : Finset (SparsePerturbation.Signature Key k) :=
    (wordFamily.product keyWords).image (fun wk i => (color (wk.1 i), wk.2 i))
  let certificates : Finset (Finset Key) := keyWords.biUnion fun key =>
    (Finset.univ.image key).powersetCard A
  have hsize : ∀ S ∈ certificates, S.card = A := by
    intro S hS
    obtain ⟨key, hk, hmem⟩ := Finset.mem_biUnion.mp hS
    exact (Finset.mem_powersetCard.mp hmem).2
  have hcover : ∀ σ ∈ signatures, ∀ b,
      ∃ S ∈ certificates, S ⊆ SparsePerturbation.oppositeKeys σ b := by
    intro σ hσ b
    obtain ⟨wk, hwk, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨hw, hk⟩ := Finset.mem_product.mp hwk
    obtain ⟨S, hSopp, hScard⟩ := Finset.exists_subset_card_eq (hA wk.1 hw wk.2 hk b)
    have hkeySupport : SparsePerturbation.oppositeKeys
        (fun i => (color (wk.1 i), wk.2 i)) b ⊆ Finset.univ.image wk.2 := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hScert : S ∈ certificates := by
      apply Finset.mem_biUnion.mpr
      refine ⟨wk.2, hk, ?_⟩
      exact Finset.mem_powersetCard.mpr ⟨hSopp.trans hkeySupport, hScard⟩
    exact ⟨S, hScert, hSopp⟩
  have hcore := rich_signature_union_bound_of_certificates
    (A := A) (B := 0) p hp hp1 false signatures ∅ certificates hsize
    (by
      intro σ hσ _
      exact hcover σ hσ false)
    (by simp)
  have hcertProb : FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (certificates.biUnion fun S =>
        FiniteProbability.cylinder S (fun _ => true)) ≤
      (certificates.card : ℝ) * p ^ A := by
    simpa using hcore
  let events := (((signatures.product Finset.univ).biUnion fun sb =>
    SparsePerturbation.targetEvent sb.1 sb.2))
  let certEvents := certificates.biUnion fun S =>
    FiniteProbability.cylinder S (fun _ => true)
  have hsubset : events ⊆ certEvents := by
    intro ξ hξ
    obtain ⟨⟨σ, b⟩, hσb, hξσ⟩ := Finset.mem_biUnion.mp hξ
    obtain ⟨hσ, hb⟩ := Finset.mem_product.mp hσb
    obtain ⟨S, hS, hSopp⟩ := hcover σ hσ b
    apply Finset.mem_biUnion.mpr
    refine ⟨S, hS, ?_⟩
    apply (FiniteProbability.mem_cylinder S (fun _ => true) ξ).2
    intro a ha
    have hforced := SparsePerturbation.targetEvent_subset_opposite_cylinder σ b hξσ
    exact (Finset.mem_filter.mp hforced).2 a (hSopp ha)
  have hw := FiniteProbability.bernoulliWeight_nonneg (Key := Key) hp (by linarith)
  have hprob := FiniteProbability.prob_mono hw hsubset
  simpa [events, signatures, certEvents] using hprob.trans hcertProb

/-- The shared-certificate bound with a crude but uniform count: each
key word contributes at most all subsets of its at-most-`k` used keys. This
trades the outer word-family factor for `2^k`. That count is useful only when
`p^A` has sufficient decay (as for the polynomially small flip probability in
the one-ninth setup); the theorem itself makes no such assumption. -/
theorem rich_wordFamily_shared_certificate_union_bound_counted
    {Label Key : Type*} [Fintype Key] [DecidableEq Key]
    {k A : ℕ} [DecidableEq (Fin k → Label)] [DecidableEq (Fin k → Key)]
    (wordFamily : Finset (Fin k → Label)) (keyWords : Finset (Fin k → Key))
    (color : Label → Bool)
    (hA : ∀ word ∈ wordFamily, ∀ key ∈ keyWords, ∀ b,
      A ≤ (SparsePerturbation.oppositeKeys
        (fun i => (color (word i), key i)) b).card)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      (((((wordFamily.product keyWords).image
        (fun wk i => (color (wk.1 i), wk.2 i))).product Finset.univ).biUnion
          fun sb => SparsePerturbation.targetEvent sb.1 sb.2)) ≤
      ((keyWords.card * 2 ^ k : ℕ) : ℝ) * p ^ A := by
  classical
  let certificates : Finset (Finset Key) := keyWords.biUnion fun key =>
    (Finset.univ.image key).powersetCard A
  have hcertCount : certificates.card ≤ keyWords.card * 2 ^ k := by
    have hlocal : ∀ key : Fin k → Key,
        ((Finset.univ.image key).powersetCard A).card ≤ 2 ^ k := by
      intro key
      have hsubset : (Finset.univ.image key).powersetCard A ⊆
          (Finset.univ.image key).powerset := by
        intro S hS
        exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
      have hsupport : (Finset.univ.image key).card ≤ k := by
        calc
          _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      calc
        _ ≤ ((Finset.univ.image key).powerset).card := Finset.card_le_card hsubset
        _ = 2 ^ (Finset.univ.image key).card := Finset.card_powerset _
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hsupport
    calc
      _ ≤ ∑ key ∈ keyWords, ((Finset.univ.image key).powersetCard A).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _key ∈ keyWords, 2 ^ k := by
        apply Finset.sum_le_sum
        intro key hk
        exact hlocal key
      _ = keyWords.card * 2 ^ k := by simp [mul_comm]
  have hshared := rich_wordFamily_shared_certificate_union_bound
    (wordFamily := wordFamily) (keyWords := keyWords) (color := color)
    hA p hp hp1
  have hcardR : (certificates.card : ℝ) ≤
      ((keyWords.card * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hcertCount
  have hpow : 0 ≤ p ^ A := pow_nonneg hp _
  simpa [certificates] using hshared.trans
    (mul_le_mul_of_nonneg_right hcardR hpow)

/-- Aggregate high-light probability for a family of short-return words
anchored at one full label. The color-word count is supplied by the actual
anchored incidence lemma, while perturbation keys are counted independently. -/
theorem anchored_short_highLight_signature_union_bound
    (mesh : AdaptiveMesh) {n M Ms D k h₀ : ℕ} (hn : 0 < n)
    (β : FullLabel D (Fin n) mesh.Label)
    {I Key : Type*} [Fintype I] [DecidableEq I] [Fintype Key] [DecidableEq Key]
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label)
    (keys : I → Fin k → Key)
    (keyWords : Finset (Fin k → Key))
    (hkeys : ∀ i, keys i ∈ keyWords)
    (hword : ∀ i, ∃ (q lam j p : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label),
      0 < q ∧ p ≤ h₀ ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p) ∧
      (word i = fun z : Fin k =>
        literalFullLabel mesh q D lam n hn (a + z.val • d)) ∧
      (∃ anchor : Fin k,
        literalFullLabel mesh q D lam n hn (a + anchor.val • d) = β))
    (ω : FullLabel D (Fin n) mesh.Label → Bool)
    (hmult : ∀ i a, (Finset.univ.filter fun z => keys i z = a).card ≤ 2)
    (havoid : ∀ i, ω ∉ shortBad (word i) Ms (1 / 3355443200 : ℝ))
    (hlight : ∀ i, (1 / 2 : ℝ) * k ≤ (lightPositions (word i) Ms).card)
    (pflip : ℝ) (hp : 0 ≤ pflip) (hp1 : pflip ≤ 1) :
    ∃ labelWords : Finset (Fin k → FullLabel D (Fin n) mesh.Label),
      labelWords.card ≤ (h₀ + 1) * h₀ ^ D * k *
        ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) ∧
      FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip)
        (((Finset.univ.image (fun i z => (ω (word i z), keys i z))).product Finset.univ).biUnion
          fun sb => SparsePerturbation.targetEvent sb.1 sb.2) ≤
        2 * ((labelWords.card * keyWords.card : ℕ) : ℝ) * pflip ^ (k / 9) := by
  classical
  obtain ⟨labelWords, hlabelCard, hsigCard⟩ :=
    card_anchoredShortColorKeySignatures_le mesh hn β word keys ω keyWords hkeys hword
  refine ⟨labelWords, hlabelCard, ?_⟩
  let signatures : Finset (SparsePerturbation.Signature Key k) :=
    Finset.univ.image (fun i z => (ω (word i z), keys i z))
  have hsupport : ∀ σ ∈ signatures, ∀ b,
      k / 9 ≤ (SparsePerturbation.oppositeKeys σ b).card := by
    intro σ hσ b
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hσ
    exact high_light_target_oppositeKeys_card_ge_div_nine
      (word i) (keys i) (hmult i) ω (havoid i) (hlight i) b
  have hprob := high_light_signature_family_probability_le signatures pflip hp hp1 hsupport
  have hcount : (signatures.card : ℝ) ≤
      ((labelWords.card * keyWords.card : ℕ) : ℝ) := by
    dsimp [signatures] at hsigCard ⊢
    exact_mod_cast hsigCard
  have hpow : 0 ≤ pflip ^ (k / 9) := pow_nonneg hp _
  calc
    _ ≤ 2 * (signatures.card : ℝ) * pflip ^ (k / 9) := hprob
    _ ≤ 2 * ((labelWords.card * keyWords.card : ℕ) : ℝ) * pflip ^ (k / 9) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by norm_num)) hpow

/-- A global signature union bound for the high-light branch: enumerate every
eligible word in a finite family together with every candidate key word. This
removes the fixed-anchor restriction from the anchored estimate. -/
theorem highLight_wordFamily_keyFamily_union_bound
    (mesh : AdaptiveMesh) {n M Ms D k h₀ : ℕ} (hn : 0 < n)
    {Key : Type*} [Fintype Key] [DecidableEq Key]
    [DecidablePred (fun w : Fin k → FullLabel D (Fin n) mesh.Label =>
      IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms)
        (D := D) (k := k) (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w)]
    (wordFamily : Finset (Fin k → FullLabel D (Fin n) mesh.Label))
    (keyWords : Finset (Fin k → Key))
    (ω : FullLabel D (Fin n) mesh.Label → Bool)
    (havoid : ∀ w ∈ wordFamily,
      IsEligibleActualShortWord mesh (n := n) (M := M) (Ms := Ms)
        (D := D) (k := k) (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w →
      ω ∉ shortBad w Ms (1 / 3355443200 : ℝ))
    (hmult : ∀ key ∈ keyWords, ∀ a : Key,
      (Finset.univ.filter fun j : Fin k => key j = a).card ≤ 2)
    (pflip : ℝ) (hp : 0 ≤ pflip) (hp1 : pflip ≤ 1) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip)
      (((((wordFamily.filter fun w => IsEligibleActualShortWord mesh
          (n := n) (M := M) (Ms := Ms) (D := D) (k := k)
          (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w).product keyWords).image
        (fun wk j => (ω (wk.1 j), wk.2 j))).product Finset.univ).biUnion
        fun sb => SparsePerturbation.targetEvent sb.1 sb.2) ≤
      2 * ((wordFamily.card * keyWords.card : ℕ) : ℝ) * pflip ^ (k / 9) := by
  classical
  let eligibleWords := wordFamily.filter fun w => IsEligibleActualShortWord mesh
    (n := n) (M := M) (Ms := Ms) (D := D) (k := k)
    (h₀ := h₀) (hn := hn) (1 / 2 : ℝ) w
  let signatures : Finset (SparsePerturbation.Signature Key k) :=
    (eligibleWords.product keyWords).image (fun wk j => (ω (wk.1 j), wk.2 j))
  have hsupport : ∀ σ ∈ signatures, ∀ b,
      k / 9 ≤ (SparsePerturbation.oppositeKeys σ b).card := by
    intro σ hσ b
    obtain ⟨wk, hwk, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨hw, hkey⟩ := Finset.mem_product.mp hwk
    have heligible := (Finset.mem_filter.mp hw).2
    exact high_light_target_oppositeKeys_card_ge_div_nine
      (fun j => wk.1 j) (fun j => wk.2 j)
      (hmult wk.2 hkey) ω (havoid wk.1 (Finset.mem_filter.mp hw).1 heligible) heligible.2 b
  have hprob := high_light_signature_family_probability_le signatures pflip hp hp1 hsupport
  have hsig : (signatures.card : ℝ) ≤
      ((wordFamily.card * keyWords.card : ℕ) : ℝ) := by
    have hc : signatures.card ≤ eligibleWords.card * keyWords.card := by
      dsimp [signatures]
      exact Finset.card_image_le.trans (by simp [eligibleWords])
    have hw : eligibleWords.card ≤ wordFamily.card := by
      exact Finset.card_filter_le _ _
    exact_mod_cast (hc.trans (Nat.mul_le_mul_right keyWords.card hw))
  have hpow : 0 ≤ pflip ^ (k / 9) := pow_nonneg hp _
  change FiniteProbability.prob (FiniteProbability.bernoulliWeight pflip)
      ((signatures.product Finset.univ).biUnion fun sb =>
        SparsePerturbation.targetEvent sb.1 sb.2) ≤ _
  calc
    _ ≤ 2 * (signatures.card : ℝ) * pflip ^ (k / 9) := hprob
    _ ≤ 2 * ((wordFamily.card * keyWords.card : ℕ) : ℝ) * pflip ^ (k / 9) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsig (by norm_num)) hpow

/-- At the one-ninth run-code flip rate, a pair of families whose logarithmic
sizes are each at most `k/1280` has high-light union probability below one
quarter. The numerical estimate uses only the verified rational bounds on `log 2`. -/
theorem oneNinth_highLight_entropy_budget
    {k : ℕ} (hk : 40 ≤ k) (wordCount keyCount : ℕ)
    (hwordpos : 0 < wordCount) (hkeypos : 0 < keyCount)
    (hword : Real.log (wordCount : ℝ) ≤ (k : ℝ) / 1280)
    (hkey : Real.log (keyCount : ℝ) ≤ (k : ℝ) / 1280)
    (pflip : ℝ) (hp0 : 0 ≤ pflip) (hp : pflip ≤ 1 / 2) :
    2 * ((wordCount * keyCount : ℕ) : ℝ) * pflip ^ (k / 9) < 1 / 4 := by
  have hprodlog : Real.log ((wordCount * keyCount : ℕ) : ℝ) =
      Real.log (wordCount : ℝ) + Real.log (keyCount : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  have hprod : ((wordCount * keyCount : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) / 640) := by
    calc
      _ ≤ Real.exp (Real.log ((wordCount * keyCount : ℕ) : ℝ)) :=
        Real.le_exp_log ((wordCount * keyCount : ℕ) : ℝ)
      _ = Real.exp (Real.log (wordCount : ℝ) + Real.log (keyCount : ℝ)) := by
        rw [hprodlog]
      _ ≤ Real.exp ((k : ℝ) / 640) := by
        apply Real.exp_le_exp.mpr
        linarith
  let n := k / 9
  have hn : (k : ℝ) / 9 - 1 ≤ (n : ℝ) := by
    dsimp [n]
    have hnat : k ≤ 9 * (k / 9) + 8 := by omega
    have hnatR : (k : ℝ) ≤ 9 * ((k / 9 : ℕ) : ℝ) + 8 := by exact_mod_cast hnat
    nlinarith
  have hknonneg : (0 : ℝ) ≤ (k : ℝ) / 9 - 1 := by
    have hkR : (40 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hloglo : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hloghi : Real.log 2 < (7 / 10 : ℝ) := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hhalf : (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
    calc
      _ = (Real.exp (Real.log (1 / 2 : ℝ))) ^ n := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))]
      _ = Real.exp ((n : ℝ) * Real.log (1 / 2 : ℝ)) := by
        rw [Real.exp_nat_mul]
      _ = Real.exp (-((n : ℝ) * Real.log 2)) := by
        rw [hloghalf]
        congr 1
        ring
  have hpow : pflip ^ n ≤ Real.exp (-((k : ℝ) / 9 - 1) * (69 / 100 : ℝ)) := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hp0 hp n
      _ = Real.exp (-((n : ℝ) * Real.log 2)) := hhalf
      _ ≤ Real.exp (-((k : ℝ) / 9 - 1) * (69 / 100 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hlogpos : 0 < Real.log 2 := by linarith
        nlinarith [mul_nonneg hknonneg (le_of_lt hlogpos), hn]
  have hexpbound :
      2 * ((wordCount * keyCount : ℕ) : ℝ) * pflip ^ n ≤
        2 * Real.exp ((k : ℝ) / 640) *
          Real.exp (-((k : ℝ) / 9 - 1) * (69 / 100 : ℝ)) := by
    calc
      _ ≤ 2 * ((wordCount * keyCount : ℕ) : ℝ) *
          Real.exp (-((k : ℝ) / 9 - 1) * (69 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 2 * Real.exp ((k : ℝ) / 640) *
          Real.exp (-((k : ℝ) / 9 - 1) * (69 / 100 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (by norm_num)) (by positivity)
  have hstrict : Real.log 2 + (k : ℝ) / 640 -
      ((k : ℝ) / 9 - 1) * (69 / 100 : ℝ) < -2 * Real.log 2 := by
    have hkR : (40 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [hloghi]
  calc
    _ ≤ 2 * Real.exp ((k : ℝ) / 640) *
        Real.exp (-((k : ℝ) / 9 - 1) * (69 / 100 : ℝ)) := hexpbound
    _ = Real.exp (Real.log 2 + (k : ℝ) / 640 -
        ((k : ℝ) / 9 - 1) * (69 / 100 : ℝ)) := by
      calc
        _ = Real.exp (Real.log 2) * Real.exp ((k : ℝ) / 640) *
            Real.exp (-((k : ℝ) / 9 - 1) * (69 / 100 : ℝ)) := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ = Real.exp (Real.log 2 + (k : ℝ) / 640 -
            ((k : ℝ) / 9 - 1) * (69 / 100 : ℝ)) := by
          calc
            _ = Real.exp (Real.log 2 + (k : ℝ) / 640) *
                Real.exp (-((k : ℝ) / 9 - 1) * (69 / 100 : ℝ)) := by
              rw [← Real.exp_add]
            _ = Real.exp ((Real.log 2 + (k : ℝ) / 640) +
                (-((k : ℝ) / 9 - 1) * (69 / 100 : ℝ))) := by
              rw [← Real.exp_add]
            _ = _ := by
              congr 1
              ring
    _ < Real.exp (-2 * Real.log 2) := Real.exp_lt_exp.mpr hstrict
    _ = 1 / 4 := by
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      calc
        _ = Real.exp (-Real.log 4) := by rw [hlog4]; congr 1; ring
        _ = (Real.exp (Real.log 4))⁻¹ := Real.exp_neg _
        _ = 1 / 4 := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num

/-- The sparse-flip union budget for all one-percent-rich words. The `k/400`
exponent is enough for the one-ninth source entropy once `k` is sufficiently
large; this is the numerical bridge from the outer rich alternative to the
same shared ambient Bernoulli assignment. -/
theorem oneNinth_rich_entropy_budget
    {k : ℕ} (hk : 40000 ≤ k) (wordCount keyCount : ℕ)
    (hwordpos : 0 < wordCount) (hkeypos : 0 < keyCount)
    (hword : Real.log (wordCount : ℝ) ≤ (k : ℝ) / 1280)
    (hkey : Real.log (keyCount : ℝ) ≤ (k : ℝ) / 1280)
    (pflip : ℝ) (hp0 : 0 ≤ pflip) (hp : pflip ≤ 1 / 2) :
    2 * ((wordCount * keyCount : ℕ) : ℝ) * pflip ^ (k / 400) < 1 / 4 := by
  have hprodlog : Real.log ((wordCount * keyCount : ℕ) : ℝ) =
      Real.log (wordCount : ℝ) + Real.log (keyCount : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  have hprod : ((wordCount * keyCount : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) / 640) := by
    calc
      _ ≤ Real.exp (Real.log ((wordCount * keyCount : ℕ) : ℝ)) :=
        Real.le_exp_log ((wordCount * keyCount : ℕ) : ℝ)
      _ = Real.exp (Real.log (wordCount : ℝ) + Real.log (keyCount : ℝ)) := by rw [hprodlog]
      _ ≤ Real.exp ((k : ℝ) / 640) := by
        apply Real.exp_le_exp.mpr
        linarith
  let n := k / 400
  have hn : (k : ℝ) / 400 - 1 ≤ (n : ℝ) := by
    dsimp [n]
    have hnat : k ≤ 400 * (k / 400) + 399 := by omega
    have hnatR : (k : ℝ) ≤ 400 * ((k / 400 : ℕ) : ℝ) + 399 := by exact_mod_cast hnat
    nlinarith
  have hknonneg : (0 : ℝ) ≤ (k : ℝ) / 400 - 1 := by
    have hkR : (40000 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hloglo : (69 / 100 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hloghi : Real.log 2 < (7 / 10 : ℝ) := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hhalf : (1 / 2 : ℝ) ^ n = Real.exp (-((n : ℝ) * Real.log 2)) := by
    calc
      _ = (Real.exp (Real.log (1 / 2 : ℝ))) ^ n := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))]
      _ = Real.exp ((n : ℝ) * Real.log (1 / 2 : ℝ)) := by rw [Real.exp_nat_mul]
      _ = Real.exp (-((n : ℝ) * Real.log 2)) := by rw [hloghalf]; congr 1; ring
  have hpow : pflip ^ n ≤ Real.exp (-((k : ℝ) / 400 - 1) * (69 / 100 : ℝ)) := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hp0 hp n
      _ = Real.exp (-((n : ℝ) * Real.log 2)) := hhalf
      _ ≤ Real.exp (-((k : ℝ) / 400 - 1) * (69 / 100 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hlogpos : 0 < Real.log 2 := by linarith
        nlinarith [mul_nonneg hknonneg (le_of_lt hlogpos), hn]
  have hexpbound :
      2 * ((wordCount * keyCount : ℕ) : ℝ) * pflip ^ n ≤
        2 * Real.exp ((k : ℝ) / 640) *
          Real.exp (-((k : ℝ) / 400 - 1) * (69 / 100 : ℝ)) := by
    calc
      _ ≤ 2 * ((wordCount * keyCount : ℕ) : ℝ) *
          Real.exp (-((k : ℝ) / 400 - 1) * (69 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod (by norm_num)) (by positivity)
  have hstrict : Real.log 2 + (k : ℝ) / 640 -
      ((k : ℝ) / 400 - 1) * (69 / 100 : ℝ) < -2 * Real.log 2 := by
    have hkR : (40000 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [hloghi]
  calc
    _ ≤ 2 * Real.exp ((k : ℝ) / 640) *
        Real.exp (-((k : ℝ) / 400 - 1) * (69 / 100 : ℝ)) := hexpbound
    _ = Real.exp (Real.log 2 + (k : ℝ) / 640 -
        ((k : ℝ) / 400 - 1) * (69 / 100 : ℝ)) := by
      rw [show (2 : ℝ) = Real.exp (Real.log 2) by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [Real.log_exp]
      ring_nf
    _ < Real.exp (-2 * Real.log 2) := Real.exp_lt_exp.mpr hstrict
    _ = 1 / 4 := by
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num,
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      calc
        _ = Real.exp (-Real.log 4) := by rw [hlog4]; congr 1; ring
        _ = (Real.exp (Real.log 4))⁻¹ := Real.exp_neg _
        _ = 1 / 4 := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]; norm_num

end OAI.QuantitativeVanDerWaerden


