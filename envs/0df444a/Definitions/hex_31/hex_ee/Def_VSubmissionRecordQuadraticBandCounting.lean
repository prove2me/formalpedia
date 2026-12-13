-- Prove2me | Definitions.hex_31.hex_ee.Def_VSubmissionRecordQuadraticBandCounting
-- name    : VSubmissionRecordQuadraticBandCounting
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:17:47.91205+00:00
-- url     : https://prove2.me/theorems/31ee12f4-0193-5738-99d0-344b76212d66
-- title:
--   Van der Waerden module Submission.Record.QuadraticBandCounting
-- statement:
--   Module `Submission.Record.QuadraticBandCounting` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_30.hex_93.Def_VSubmissionOAICombinatoricsProgressionColoringSignatureCounting
import Definitions.hex_8a.hex_95.Def_VSubmissionOAICombinatoricsProgressionColoringGlobalLabelWords
import Definitions.hex_de.hex_e6.Def_VSubmissionOAICombinatoricsProgressionColoringMeshPartitions
import Definitions.hex_cd.hex_9f.Def_VSubmissionOAICombinatoricsProgressionColoringKeyMultiplicity
import Definitions.hex_55.hex_03.Def_VSubmissionOAICombinatoricsProgressionColoringCyclicSignatures
import Definitions.hex_2e.hex_57.Def_VSubmissionRecordShortPeriodIncidence
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

open scoped BigOperators

/-- Lift a quadratic coefficient triple to affine-comparison coordinates. -/
def quadraticThresholdPoint (θ : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![1, θ 0, θ 1, θ 2]

/-- Coefficients of the affine threshold `b - quadraticValue θ j`. -/
def quadraticThresholdVector (j b : ℕ) : Fin 4 → ℝ :=
  ![(b : ℝ), -1, -(j : ℝ), -((j : ℝ) ^ 2)]

theorem linearValue_quadraticThresholdVector (j b : ℕ) (θ : Fin 3 → ℝ) :
    Arrangement.linearValue (quadraticThresholdVector j b) (quadraticThresholdPoint θ) =
      (b : ℝ) - quadraticValue θ j := by
  simp [Arrangement.linearValue, quadraticThresholdVector, quadraticThresholdPoint,
    quadraticValue, Fin.sum_univ_succ]
  ring

/-- On a bounded interval, the floor is determined by which integer
thresholds lie strictly above the value. Equality at a threshold is included
on the non-strict side and therefore causes no ambiguity. -/
theorem floor_eq_of_strict_upper_thresholds {B : ℕ} {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (B : ℝ)) (hy : 0 ≤ y ∧ y ≤ (B : ℝ))
    (h : ∀ b : Fin B,
      (0 < (b.val : ℝ) + 1 - x) ↔ (0 < (b.val : ℝ) + 1 - y)) :
    Int.floor x = Int.floor y := by
  apply le_antisymm
  · by_contra hxy
    have hxy : Int.floor y < Int.floor x := lt_of_not_ge hxy
    have hfloorY : 0 ≤ Int.floor y := Int.floor_nonneg.mpr hy.1
    have hfloorX : Int.floor x ≤ (B : ℤ) := by
      have hle := Int.floor_le x
      exact_mod_cast hle.trans hx.2
    have hgap : Int.floor y + 1 ≤ Int.floor x := by omega
    have hbound : Int.floor y < (B : ℤ) := by omega
    have hto : ((Int.floor y).toNat : ℤ) = Int.floor y :=
      Int.toNat_of_nonneg hfloorY
    have hbound' : ((Int.floor y).toNat : ℤ) < (B : ℤ) := by rw [hto]; exact hbound
    have hboundNat : (Int.floor y).toNat < B := by exact_mod_cast hbound'
    let b : Fin B := ⟨(Int.floor y).toNat, hboundNat⟩
    have hb : (b.val : ℝ) + 1 = (Int.floor y : ℝ) + 1 := by
      change ((Int.floor y).toNat : ℝ) + 1 = _
      have htoR : ((Int.floor y).toNat : ℝ) = (Int.floor y : ℝ) := by exact_mod_cast hto
      rw [htoR]
    have hylt : y < (Int.floor y : ℝ) + 1 := Int.lt_floor_add_one y
    have hpos : 0 < (b.val : ℝ) + 1 - y := by rw [hb]; linarith
    have hnonpos : (b.val : ℝ) + 1 - x ≤ 0 := by
      rw [hb]
      have hgapR : (Int.floor y : ℝ) + 1 ≤ (Int.floor x : ℝ) := by exact_mod_cast hgap
      have hfloorXle : (Int.floor x : ℝ) ≤ x := Int.floor_le x
      linarith
    have hiff := (h b).2 hpos
    linarith
  · by_contra hyx
    have hyx : Int.floor x < Int.floor y := lt_of_not_ge hyx
    have hfloorX : 0 ≤ Int.floor x := Int.floor_nonneg.mpr hx.1
    have hfloorY : Int.floor y ≤ (B : ℤ) := by
      have hle := Int.floor_le y
      exact_mod_cast hle.trans hy.2
    have hgap : Int.floor x + 1 ≤ Int.floor y := by omega
    have hbound : Int.floor x < (B : ℤ) := by omega
    have hto : ((Int.floor x).toNat : ℤ) = Int.floor x :=
      Int.toNat_of_nonneg hfloorX
    have hbound' : ((Int.floor x).toNat : ℤ) < (B : ℤ) := by rw [hto]; exact hbound
    have hboundNat : (Int.floor x).toNat < B := by exact_mod_cast hbound'
    let b : Fin B := ⟨(Int.floor x).toNat, hboundNat⟩
    have hb : (b.val : ℝ) + 1 = (Int.floor x : ℝ) + 1 := by
      change ((Int.floor x).toNat : ℝ) + 1 = _
      have htoR : ((Int.floor x).toNat : ℝ) = (Int.floor x : ℝ) := by exact_mod_cast hto
      rw [htoR]
    have hxlt : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
    have hpos : 0 < (b.val : ℝ) + 1 - x := by rw [hb]; linarith
    have hnonpos : (b.val : ℝ) + 1 - y ≤ 0 := by
      rw [hb]
      have hgapR : (Int.floor x : ℝ) + 1 ≤ (Int.floor y : ℝ) := by exact_mod_cast hgap
      have hfloorYle : (Int.floor y : ℝ) ≤ y := Int.floor_le y
      linarith
    have hiff := (h b).1 hpos
    linarith

/-- A sharper count for bounded quadratic-floor words. Only positive affine
threshold supports are needed; in four homogenized coordinates their number
is quartic in the number of comparisons. This saves the factor needed for
uniform sparse-key entropy estimates. -/
theorem finite_quadraticFloorWords_sharp (k B : ℕ) :
    ∃ W : Finset (Fin k → ℤ),
      (∀ w, w ∈ W ↔ ∃ θ ∈ boundedQuadraticDomain k B,
        quadraticFloorWord k θ = w) ∧
      W.card ≤ 5 * (k * B + 1) ^ 4 := by
  classical
  let v : Fin k × Fin B → Fin 4 → ℝ := fun p =>
    quadraticThresholdVector p.1.val (p.2.val + 1)
  let supports := Arrangement.thresholdFamily v
  let T := supports.filter fun s =>
    ∃ θ ∈ boundedQuadraticDomain k B, ∀ i, i ∈ s ↔
      0 < Arrangement.linearValue (v i) (quadraticThresholdPoint θ)
  have hrep : ∀ t : T, ∃ θ ∈ boundedQuadraticDomain k B,
      ∀ i, i ∈ t.val ↔
        0 < Arrangement.linearValue (v i) (quadraticThresholdPoint θ) := by
    intro t
    exact (Finset.mem_filter.mp t.property).2
  choose θ hθ hsign using hrep
  let W := T.attach.image (fun t => quadraticFloorWord k (θ t))
  refine ⟨W, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      change w ∈ T.attach.image (fun t => quadraticFloorWord k (θ t)) at hw
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨θ t, hθ t, rfl⟩
    · rintro ⟨η, hη, rfl⟩
      change quadraticFloorWord k η ∈ T.attach.image (fun t => quadraticFloorWord k (θ t))
      let s := Finset.univ.filter fun i =>
        0 < Arrangement.linearValue (v i) (quadraticThresholdPoint η)
      have hs : s ∈ supports := by
        apply (Arrangement.mem_thresholdFamily v s).2
        exact ⟨quadraticThresholdPoint η, fun i => by simp [s]⟩
      have hfilter : s ∈ T := by
        apply Finset.mem_filter.mpr
        exact ⟨hs, η, hη, fun i => by simp [s]⟩
      let t : T := ⟨s, hfilter⟩
      refine Finset.mem_image.mpr ⟨t, Finset.mem_attach _ _, ?_⟩
      have heq : quadraticFloorWord k (θ t) = quadraticFloorWord k η := by
        funext j
        apply floor_eq_of_strict_upper_thresholds (hθ t j) (hη j)
        intro b
        let i : Fin k × Fin B := (j, b)
        have hleft := (hsign t i).symm
        have hright : i ∈ s ↔
            0 < Arrangement.linearValue (v i) (quadraticThresholdPoint η) := by
          simp [s]
        have hmem : i ∈ t.val ↔ i ∈ s := Iff.rfl
        have hb1 := hleft.trans (hmem.trans hright)
        simp [i, v, linearValue_quadraticThresholdVector, Nat.cast_add] at hb1 ⊢
        exact hb1
      simp [heq]
  · calc
      W.card ≤ T.card := Finset.card_image_le.trans (by simp)
      _ ≤ supports.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 5 * (k * B + 1) ^ 4 := by
        dsimp [supports, v]
        have h := Arrangement.card_thresholdFamily_le
          (fun p : Fin k × Fin B => quadraticThresholdVector p.1.val (p.2.val + 1))
        simpa [Fintype.card_prod, Fintype.card_fin] using h

/-- A global family of coordinatewise affine words of adaptive-mesh box
labels. Its entropy is `O(D log k)`; no first-system/color labels are counted. -/
theorem exists_adaptiveBoxWord_family (mesh : AdaptiveMesh) (D k : ℕ) :
    ∃ S : Finset (Fin k → Fin D → mesh.Label),
      (∀ a b : Fin D → ℝ,
        (fun j i => (adaptivePartition mesh).word k (a i) (b i) j) ∈ S) ∧
      S.card ≤ (16 * (3 * k ^ 2 * Fintype.card mesh.Label + 1) ^ 6) ^ D := by
  classical
  obtain ⟨W, hW, hcard⟩ := (adaptivePartition mesh).exists_word_family k
  let decode : (Fin D → Fin k → mesh.Label) → (Fin k → Fin D → mesh.Label) :=
    fun f j i => f i j
  let S := (coordinateFamily (fun _ : Fin D => W)).image decode
  refine ⟨S, ?_, ?_⟩
  · intro a b
    apply Finset.mem_image.mpr
    refine ⟨(fun i j => (adaptivePartition mesh).word k (a i) (b i) j), ?_, rfl⟩
    change (fun i => (adaptivePartition mesh).word k (a i) (b i)) ∈
      coordinateFamily (fun _ : Fin D => W)
    exact Fintype.mem_piFinset.mpr (fun i => hW (a i) (b i))
  · exact card_decoded_coordinateFamily_le
      (fun _ : Fin D => W) decode (fun _ => hcard)

/-- Signature count for an affine vector path using the sharper band family. -/
theorem card_affineNormSignatures_le_sharp
    {ι : Type*} {Label : Type*} {Box : Type*} {k D B : ℕ}
    [DecidableEq Label] [DecidableEq Box]
    (P : Finset ι) (labels : ι → Fin k → Label)
    (point : ι → Fin k → Vec D)
    (color : Label → Bool) (boxOf : Label → Box)
    (haff : ∀ p ∈ P, ∃ A C : Vec D,
      ∀ j : Fin k, point p j = fun i => A i + (j.val : ℝ) * C i)
    (hbound : ∀ p ∈ P, ∀ j, 0 ≤ normSq (point p j) ∧
      normSq (point p j) ≤ (B : ℝ)) :
    (P.image (fun p => literalSignature color boxOf (labels p)
      (fun j => ⌊normSq (point p j)⌋))).card ≤
      (P.image labels).card * (5 * (k * B + 1) ^ 4) := by
  classical
  obtain ⟨W, hW, hcard⟩ := finite_quadraticFloorWords_sharp k B
  have hband (p : ι) (hp : p ∈ P) :
      (fun j : Fin k => ⌊normSq (point p j)⌋) ∈ W := by
    obtain ⟨A, C, hAC⟩ := haff p hp
    let coeff := normSqCoefficients A C
    have hdomain : coeff ∈ boundedQuadraticDomain k B := by
      intro j
      rw [quadraticValue_normSqCoefficients, ← hAC j]
      exact hbound p hp j
    apply (hW _).2
    refine ⟨coeff, hdomain, ?_⟩
    funext j
    simp only [quadraticFloorWord]
    rw [quadraticValue_normSqCoefficients, ← hAC j]
  exact (card_literalSignatures_le_mul P labels
    (fun p j => ⌊normSq (point p j)⌋) color boxOf W hband).trans
    (Nat.mul_le_mul_left _ hcard)

/-- The sharper affine-band count specialized to the actual centered cyclic
representatives; the natural range is the proven `D*q^2` norm-square bound. -/
theorem card_affine_yRep_signatures_le_sharp
    {ι : Type*} {Label : Type*} {Box : Type*} {k q D dilation : ℕ}
    [DecidableEq Label] [DecidableEq Box]
    (P : Finset ι) (labels : ι → Fin k → Label)
    (n : ι → Fin k → CyclicGroup q D)
    (color : Label → Bool) (boxOf : Label → Box)
    (haff : ∀ p ∈ P, ∃ A C : Vec D, ∀ j : Fin k,
      (fun i => (q : ℝ) * yRep q D dilation (n p j) i) =
        fun i => A i + (j.val : ℝ) * C i) :
    (P.image (fun p => literalSignature color boxOf (labels p)
      (fun j => ⌊normSq (fun i => (q : ℝ) * yRep q D dilation (n p j) i)⌋))).card ≤
      (P.image labels).card * (5 * (k * (D * q ^ 2) + 1) ^ 4) := by
  apply card_affineNormSignatures_le_sharp P labels
    (fun p j i => (q : ℝ) * yRep q D dilation (n p j) i) color boxOf haff
  intro p hp j
  exact normSq_scaled_yRep_bounds q D dilation (n p j)

/-- Count actual perturbation-key words for a finite family of cyclic
progressions whose scaled representatives are affine. The box-coordinate
family is the second mesh only; first-system color words are absent. -/
theorem card_actualPerturbationKeyWords_le_sharp
    (mesh : AdaptiveMesh) {q D dilation k : ℕ} (hq : 0 < q)
    (P : Finset (CyclicGroup q D × CyclicGroup q D))
    (haff : ∀ ad ∈ P, ∃ A C : Vec D, ∀ j : Fin k,
      scaledYRep q D dilation (ad.1 + (j.val : CyclicGroup q D) * ad.2) =
        fun i => A i + (j.val : ℝ) * C i) :
    (P.image (fun ad (j : Fin k) =>
      perturbationKey mesh q D dilation (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card ≤
      (16 * (3 * k ^ 2 * Fintype.card mesh.Label + 1) ^ 6) ^ D *
        (5 * (k * (D * q ^ 2) + 1) ^ 4) := by
  classical
  let boxes : (CyclicGroup q D × CyclicGroup q D) → Fin k → Fin D → mesh.Label :=
    fun ad j i => secondBox mesh q D dilation
      (ad.1 + (j.val : CyclicGroup q D) * ad.2) i
  let path : (CyclicGroup q D × CyclicGroup q D) → Fin k → CyclicGroup q D :=
    fun ad j => ad.1 + (j.val : CyclicGroup q D) * ad.2
  obtain ⟨BW, hBW, hBWcard⟩ := exists_adaptiveBoxWord_family mesh D k
  have hboxes (ad : CyclicGroup q D × CyclicGroup q D) : boxes ad ∈ BW := by
    have htemp := hBW (fun i => yRep q D dilation ad.1 i + 1 / 2)
      (fun i => yRep q D dilation ad.2 i)
    have heq : boxes ad =
        (fun j i => (adaptivePartition mesh).word k
          (yRep q D dilation ad.1 i + 1 / 2) (yRep q D dilation ad.2 i) j) := by
      funext j i
      change mesh.meshLabel (yRep q D dilation (ad.1 + (j.val : CyclicGroup q D) * ad.2) i) = _
      rw [← adaptivePartition_label]
      obtain ⟨z, hz⟩ := yRep_ap_congr hq dilation ad.1 ad.2 j.val i
      simp only [nsmul_eq_mul] at hz
      apply CirclePartition.label_eq_of_sub_int _ z
      linarith [hz]
    rw [heq]
    exact htemp
  have hlabels : (P.image boxes).card ≤ BW.card := by
    apply Finset.card_le_card
    intro w hw
    obtain ⟨ad, had, rfl⟩ := Finset.mem_image.mp hw
    exact hboxes ad
  let color : (Fin D → mesh.Label) → Bool := fun _ => false
  let sig : (CyclicGroup q D × CyclicGroup q D) →
      Fin k → Bool × ((Fin D → mesh.Label) × ℤ) := fun ad =>
    literalSignature color id (boxes ad)
      (fun j => ⌊normSq (scaledYRep q D dilation (path ad j))⌋)
  have hsigcount : (P.image sig).card ≤
      (P.image boxes).card * (5 * (k * (D * q ^ 2) + 1) ^ 4) := by
    exact card_affine_yRep_signatures_le_sharp P boxes path color id haff
  let keyWord : (CyclicGroup q D × CyclicGroup q D) →
      Fin k → (Fin D → mesh.Label) × ℤ := fun ad j =>
        perturbationKey mesh q D dilation (path ad j)
  let encode : (Fin k → (Fin D → mesh.Label) × ℤ) →
      Fin k → Bool × ((Fin D → mesh.Label) × ℤ) := fun w j => (false, w j)
  have hpoint (ad : CyclicGroup q D × CyclicGroup q D) :
      sig ad = encode (keyWord ad) := by
    funext j
    simp [sig, keyWord, encode, boxes, path, literalSignature, color,
      perturbationKey, yGeometricKey, geometricKey]
  have hencode : Function.Injective encode := by
    intro x y h
    funext j
    exact congrArg (fun z : Bool × ((Fin D → mesh.Label) × ℤ) => z.2) (congrFun h j)
  have himage : P.image sig = (P.image keyWord).image encode := by
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨ad, had, rfl⟩
      exact ⟨keyWord ad, ⟨ad, had, rfl⟩, hpoint ad⟩
    · rintro ⟨v, ⟨ad, had, rfl⟩, rfl⟩
      exact ⟨ad, had, (hpoint ad).symm⟩
  have hkeycard : (P.image keyWord).card = (P.image sig).card := by
    rw [himage, Finset.card_image_of_injective _ hencode]
  calc
    (P.image keyWord).card = (P.image sig).card := hkeycard
    _ ≤ (P.image boxes).card * (5 * (k * (D * q ^ 2) + 1) ^ 4) := hsigcount
    _ ≤ BW.card * (5 * (k * (D * q ^ 2) + 1) ^ 4) :=
      Nat.mul_le_mul_right _ hlabels
    _ ≤ (16 * (3 * k ^ 2 * Fintype.card mesh.Label + 1) ^ 6) ^ D *
          (5 * (k * (D * q ^ 2) + 1) ^ 4) := Nat.mul_le_mul_right _ hBWcard

/-- Counting labels and perturbation keys separately bounds the literal
color/key signatures by the product, without requiring injectivity of either
encoding. -/
theorem card_colorKeySignatureFamily_le_product
    {ι Label Key : Type*} [DecidableEq Label] [DecidableEq Key]
    {k : ℕ} (P : Finset ι) (labels : ι → Fin k → Label)
    (keys : ι → Fin k → Key) (color : Label → Bool)
    (labelWords : Finset (Fin k → Label)) (keyWords : Finset (Fin k → Key))
    (hlabels : ∀ p ∈ P, labels p ∈ labelWords)
    (hkeys : ∀ p ∈ P, keys p ∈ keyWords) :
    (P.image (fun p j => (color (labels p j), keys p j))).card ≤
      labelWords.card * keyWords.card := by
  classical
  let pairWord (p : ι) := (labels p, keys p)
  let pairWords := P.image pairWord
  let encode : (Fin k → Label) × (Fin k → Key) → Fin k → Bool × Key :=
    fun w j => (color (w.1 j), w.2 j)
  have himage : P.image (fun p j => (color (labels p j), keys p j)) =
      pairWords.image encode := by
    ext w
    simp [pairWords, pairWord, encode]
  have hpair : pairWords ⊆ labelWords.product keyWords := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_product.mpr ⟨hlabels p hp, hkeys p hp⟩
  calc
    (P.image (fun p j => (color (labels p j), keys p j))).card =
        (pairWords.image encode).card := congrArg Finset.card himage
    _ ≤ pairWords.card := Finset.card_image_le
    _ ≤ (labelWords.product keyWords).card := Finset.card_le_card hpair
    _ = labelWords.card * keyWords.card := Finset.card_product _ _

/-- For short-return words passing through one fixed full label, the
first-system color-word contribution is bounded by the anchored run family.
This combines that incidence bound with any independently supplied finite
family covering the perturbation keys. -/
theorem card_anchoredShortColorKeySignatures_le
    (mesh : AdaptiveMesh) {n M D k h₀ : ℕ} (hn : 0 < n)
    (β : FullLabel D (Fin n) mesh.Label)
    {I Key : Type*} [Fintype I] [DecidableEq I] [Fintype Key] [DecidableEq Key]
    (word : I → Fin k → FullLabel D (Fin n) mesh.Label)
    (keys : I → Fin k → Key)
    (color : FullLabel D (Fin n) mesh.Label → Bool)
    (keyWords : Finset (Fin k → Key))
    (hkeys : ∀ i, keys i ∈ keyWords)
    (hword : ∀ i, ∃ (q lam j p : ℕ) (a d : CyclicGroup q D)
      (βheavy : FullLabel D (Fin n) mesh.Label),
      0 < q ∧ p ≤ h₀ ∧
      Nonempty (IsHeavyLabelReturn mesh q D lam n k M hn a d βheavy j p) ∧
      word i = (fun z : Fin k =>
        literalFullLabel mesh q D lam n hn (a + z.val • d)) ∧
      (∃ anchor : Fin k,
        literalFullLabel mesh q D lam n hn (a + anchor.val • d) = β)) :
    ∃ labelWords : Finset (Fin k → FullLabel D (Fin n) mesh.Label),
      labelWords.card ≤ (h₀ + 1) * h₀ ^ D * k *
        ShortPeriodIncidence.coordinateBudget mesh (2 * M) k ^ (2 * D) ∧
      (Finset.univ.image (fun i z => (color (word i z), keys i z))).card ≤
        labelWords.card * keyWords.card := by
  classical
  obtain ⟨labelWords, hcard, hcover⟩ :=
    ShortPeriodIncidence.short_words_through mesh n M D k h₀ hn β
  refine ⟨labelWords, hcard, ?_⟩
  apply card_colorKeySignatureFamily_le_product Finset.univ word keys color
    labelWords keyWords ?_ (by intro i hi; exact hkeys i)
  intro i _
  obtain ⟨q, lam, j, p, a, d, βheavy, hq, hp, ⟨R⟩, hw, ⟨anchor, hanchor⟩⟩ := hword i
  rw [hw]
  exact hcover hq hp R ⟨anchor, hanchor⟩

/-- The source's complete affine-progression family has the improved
second-mesh-only perturbation-key count. This is the actual candidate family
used by cyclic signature arguments, before any color-word factor is added. -/
theorem card_affineProgressionPerturbationKeyWords_le_sharp
    (mesh : AdaptiveMesh) {q D dilation k : ℕ} (hq : 0 < q)
    [NeZero (q ^ D)] :
    ((CyclicColoring.affineProgressions q D dilation k).image (fun ad (j : Fin k) =>
      perturbationKey mesh q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card ≤
      (16 * (3 * k ^ 2 * Fintype.card mesh.Label + 1) ^ 6) ^ D *
        (5 * (k * (D * q ^ 2) + 1) ^ 4) := by
  apply card_actualPerturbationKeyWords_le_sharp mesh hq
  intro ad had
  obtain ⟨_, A, B, hAB⟩ := (CyclicColoring.mem_affineProgressions ad).mp had
  refine ⟨fun i => (q : ℝ) * A i, fun i => (q : ℝ) * B i, ?_⟩
  intro j
  funext i
  change (q : ℝ) * yRep q D dilation
      (ad.1 + (j.val : CyclicGroup q D) * ad.2) i = _
  rw [hAB j]
  ring

/-- A coarse polynomialization of the actual sharp key-word count. For the
source mesh-size hypothesis and `D ≤ k`, the box factor costs at most
`k^(100 D)` and the quartic band factor at most `k^20 q^8`. This keeps the
important eight powers of the prime-power modulus explicit. -/
theorem card_affineProgressionPerturbationKeyWords_le_qpow_eight
    (mesh : AdaptiveMesh) {q D dilation k : ℕ} (hq : 0 < q)
    [NeZero (q ^ D)] (hk : 3 ≤ k) (hD : D ≤ k)
    (hlabel : Fintype.card mesh.Label ≤ k ^ 4) :
    ((CyclicColoring.affineProgressions q D dilation k).image (fun ad (j : Fin k) =>
      perturbationKey mesh q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card ≤
      k ^ (100 * D + 20) * q ^ 8 := by
  have hsharp := card_affineProgressionPerturbationKeyWords_le_sharp
    mesh hq (q := q) (D := D) (dilation := dilation) (k := k)
  have hbase : 16 * (3 * k ^ 2 * Fintype.card mesh.Label + 1) ^ 6 ≤ k ^ 100 := by
    have hlabel' : 3 * k ^ 2 * Fintype.card mesh.Label + 1 ≤ 4 * k ^ 6 := by
      have hmul := Nat.mul_le_mul_left (3 * k ^ 2) hlabel
      have hk1 : 1 ≤ k := by omega
      have hk6 : 1 ≤ k ^ 6 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hpow : (3 * k ^ 2 * Fintype.card mesh.Label + 1) ^ 6 ≤ (4 * k ^ 6) ^ 6 :=
      Nat.pow_le_pow_left hlabel' 6
    have hk64 : 3 ^ 64 ≤ k ^ 64 := Nat.pow_le_pow_left (by omega : 3 ≤ k) 64
    have hconst : 65536 ≤ k ^ 64 := by
      exact (by norm_num : 65536 ≤ 3 ^ 64).trans hk64
    have hbase' : 16 * (4 * k ^ 6) ^ 6 ≤ k ^ 100 := by
      have hkpos : 0 < k := by omega
      have hkpow : (k : ℝ) ^ 100 = (k : ℝ) ^ 36 * (k : ℝ) ^ 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast]
        norm_num
        ring
      have hc : (65536 : ℝ) ≤ (k : ℝ) ^ 64 := by exact_mod_cast hconst
      have hm := mul_le_mul_of_nonneg_left hc (show 0 ≤ (k : ℝ) ^ 36 by positivity)
      have hr : (16 * (4 * k ^ 6) ^ 6 : ℕ) = 65536 * k ^ 36 := by ring
      have hreal : (65536 : ℝ) * (k : ℝ) ^ 36 ≤ (k : ℝ) ^ 100 := by
        rw [hkpow]
        nlinarith [hm]
      calc
        _ = 65536 * k ^ 36 := hr
        _ ≤ k ^ 100 := by exact_mod_cast hreal
    exact (Nat.mul_le_mul_left 16 hpow).trans hbase'
  have hband : 5 * (k * (D * q ^ 2) + 1) ^ 4 ≤ k ^ 20 * q ^ 8 := by
    have hDq : k * (D * q ^ 2) ≤ k ^ 2 * q ^ 2 := by
      calc
        _ ≤ k * (k * q ^ 2) := Nat.mul_le_mul_left k (Nat.mul_le_mul_right (q ^ 2) hD)
        _ = k ^ 2 * q ^ 2 := by ring
    have hq1 : 1 ≤ q := Nat.succ_le_iff.mpr hq
    have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hkq : 1 ≤ k ^ 2 * q ^ 2 := Nat.mul_le_mul hk2 hq2
    have hsum : k * (D * q ^ 2) + 1 ≤ 2 * k ^ 2 * q ^ 2 := by nlinarith
    have hpow := Nat.pow_le_pow_left hsum 4
    have hconst : 80 ≤ k ^ 12 := by
      have hk4 : 3 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left (by omega : 3 ≤ k) 4
      have h80 : 80 ≤ 3 ^ 4 := by norm_num
      have hk8 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ (by omega)
      nlinarith [Nat.mul_le_mul_left (k ^ 8) hk4]
    have hfactor : 5 * (2 * k ^ 2 * q ^ 2) ^ 4 ≤ k ^ 20 * q ^ 8 := by
      have hconst' : 80 * k ^ 8 ≤ k ^ 20 := by
        calc
          _ ≤ (k ^ 12) * k ^ 8 := Nat.mul_le_mul_right (k ^ 8) hconst
          _ = k ^ 20 := by ring
      have hconst'' := Nat.mul_le_mul_right (q ^ 8) hconst'
      calc
        _ = 80 * k ^ 8 * q ^ 8 := by ring
        _ ≤ k ^ 20 * q ^ 8 := hconst''
    exact (Nat.mul_le_mul_left 5 hpow).trans hfactor
  calc
    _ ≤ (16 * (3 * k ^ 2 * Fintype.card mesh.Label + 1) ^ 6) ^ D *
        (5 * (k * (D * q ^ 2) + 1) ^ 4) := hsharp
    _ ≤ (k ^ 100) ^ D * (k ^ 20 * q ^ 8) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase D) hband
    _ = k ^ (100 * D + 20) * q ^ 8 := by
      rw [← pow_mul]
      ring

end OAI.QuantitativeVanDerWaerden


