-- Prove2me | Definitions.hex_3e.hex_4a.Def_VSubmissionRecordRankedRichBound
-- name    : VSubmissionRecordRankedRichBound
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T09:02:10.736253+00:00
-- url     : https://prove2.me/theorems/3e4a7728-b1d0-54d1-b6be-8170cf14a35f
-- title:
--   Van der Waerden module Submission.Record.RankedRichBound
-- statement:
--   Module `Submission.Record.RankedRichBound` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_f4.hex_68.Def_VSubmissionRecordFlipCover
import Definitions.hex_46.hex_43.Def_VSubmissionRecordCoordinatePivot
import Definitions.hex_a9.hex_f9.Def_VSubmissionRecordDigitRank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! A bridge from bounded integer certificate codes to the existing rich-event
union bound. The geometric construction of such codes remains a separate
obligation. -/
namespace OAI.QuantitativeVanDerWaerden

/-- Bound rich-signature events by counting injectively encoded certificates
through bounded integer coordinates. This lets a future geometric digit-rank
argument supply an `R`-coordinate code bound directly. -/
theorem rich_signature_union_bound_of_boundedCertificateCodes
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B m bound : ℕ}
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    (signatures fallback : Finset (SparsePerturbation.Signature Key k))
    (certificates : Finset (Finset Key))
    (hcertificateSize : ∀ S ∈ certificates, S.card = A)
    (hcertificateCover : ∀ σ ∈ signatures, σ ∉ fallback →
      ∃ S ∈ certificates, S ⊆ SparsePerturbation.oppositeKeys σ b)
    (hfallbackFlips : ∀ σ ∈ fallback,
      B ≤ (SparsePerturbation.oppositeKeys σ b).card)
    (encode : Finset Key → Fin m → ℤ)
    (hinj : ∀ S ∈ certificates, ∀ T ∈ certificates,
      encode S = encode T → S = T)
    (hbounded : ∀ S ∈ certificates, ∀ i,
      -(bound : ℤ) ≤ encode S i ∧ encode S i ≤ bound) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      ((certificates.biUnion fun S =>
          FiniteProbability.cylinder S (fun _ => true)) ∪
        (fallback.biUnion fun σ => SparsePerturbation.targetEvent σ b)) ≤
      ((2 * bound + 1 : ℕ) ^ m : ℝ) * p ^ A +
        (fallback.card : ℝ) * p ^ B := by
  have hcode : certificates.card ≤ (2 * bound + 1) ^ m := by
    have hcode' := DigitRank.ncard_le_boundedIntegerCode_of_injOn m bound
      (certificates : Set (Finset Key)) encode
      (fun S hS T hT hST => hinj S hS T hT hST)
      (fun S hS i => hbounded S hS i)
    simpa using hcode'
  have hcodeR : (certificates.card : ℝ) ≤ ((2 * bound + 1 : ℕ) ^ m : ℝ) := by
    exact_mod_cast hcode
  calc
    _ ≤ (certificates.card : ℝ) * p ^ A +
        (fallback.card : ℝ) * p ^ B :=
      rich_signature_union_bound_of_certificates p hp hp1 b signatures fallback
        certificates hcertificateSize hcertificateCover hfallbackFlips
    _ ≤ ((2 * bound + 1 : ℕ) ^ m : ℝ) * p ^ A +
        (fallback.card : ℝ) * p ^ B := by
      exact add_le_add (mul_le_mul_of_nonneg_right hcodeR (pow_nonneg hp _)) le_rfl

/-- Rich-signature union bound when certificates admit an injective bounded
integer encoding inside a rational subspace; the certificate-count cost is
then exponential only in the subspace dimension. -/
theorem rich_signature_union_bound_of_subspaceCertificateCodes
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B D bound : ℕ}
    (V : Submodule ℚ (Fin D → ℚ))
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    (signatures fallback : Finset (SparsePerturbation.Signature Key k))
    (certificates : Finset (Finset Key))
    (hcertificateSize : ∀ S ∈ certificates, S.card = A)
    (hcertificateCover : ∀ σ ∈ signatures, σ ∉ fallback →
      ∃ S ∈ certificates, S ⊆ SparsePerturbation.oppositeKeys σ b)
    (hfallbackFlips : ∀ σ ∈ fallback,
      B ≤ (SparsePerturbation.oppositeKeys σ b).card)
    (encode : Finset Key → Fin D → ℤ)
    (hinj : ∀ S ∈ certificates, ∀ T ∈ certificates,
      encode S = encode T → S = T)
    (hbounded : ∀ S ∈ certificates, ∀ i,
      -(bound : ℤ) ≤ encode S i ∧ encode S i ≤ bound)
    (hsubspace : ∀ S ∈ certificates,
      (fun i => (encode S i : ℚ)) ∈ V) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      ((certificates.biUnion fun S =>
          FiniteProbability.cylinder S (fun _ => true)) ∪
        (fallback.biUnion fun σ => SparsePerturbation.targetEvent σ b)) ≤
      ((2 * bound + 1 : ℕ) ^ Module.finrank ℚ V : ℝ) * p ^ A +
        (fallback.card : ℝ) * p ^ B := by
  have hcount : certificates.card ≤
      (2 * bound + 1) ^ Module.finrank ℚ V :=
    DigitRank.card_le_bounded_subspace_codes certificates V encode hinj hbounded hsubspace
  have hcountR : (certificates.card : ℝ) ≤
      ((2 * bound + 1 : ℕ) ^ Module.finrank ℚ V : ℝ) := by exact_mod_cast hcount
  calc
    _ ≤ (certificates.card : ℝ) * p ^ A + (fallback.card : ℝ) * p ^ B :=
      rich_signature_union_bound_of_certificates p hp hp1 b signatures fallback
        certificates hcertificateSize hcertificateCover hfallbackFlips
    _ ≤ ((2 * bound + 1 : ℕ) ^ Module.finrank ℚ V : ℝ) * p ^ A +
        (fallback.card : ℝ) * p ^ B := by
      exact add_le_add (mul_le_mul_of_nonneg_right hcountR (pow_nonneg hp _)) le_rfl

/-- Rich-event union bound when the certificate family is injectively encoded
by bounded integer vectors lying in one affine fiber of `r` independent
rational forms. The certificate entropy is then paid with exponent `D-r`. -/
theorem rich_signature_union_bound_of_formFiberCertificateCodes
    {Key : Type*} [Fintype Key] [DecidableEq Key] {k A B r D bound : ℕ}
    (u : Fin r → Fin D → ℚ) (hu : LinearIndependent ℚ u) (c : Fin r → ℚ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool)
    (signatures fallback : Finset (SparsePerturbation.Signature Key k))
    (certificates : Finset (Finset Key))
    (hcertificateSize : ∀ S ∈ certificates, S.card = A)
    (hcertificateCover : ∀ σ ∈ signatures, σ ∉ fallback →
      ∃ S ∈ certificates, S ⊆ SparsePerturbation.oppositeKeys σ b)
    (hfallbackFlips : ∀ σ ∈ fallback,
      B ≤ (SparsePerturbation.oppositeKeys σ b).card)
    (encode : Finset Key → Fin D → ℤ)
    (hinj : ∀ S ∈ certificates, ∀ T ∈ certificates,
      encode S = encode T → S = T)
    (hbounded : ∀ S ∈ certificates, ∀ i,
      -(bound : ℤ) ≤ encode S i ∧ encode S i ≤ bound)
    (hforms : ∀ S ∈ certificates, ∀ j,
      (∑ i, (encode S i : ℚ) * u j i) = c j) :
    FiniteProbability.prob (FiniteProbability.bernoulliWeight p)
      ((certificates.biUnion fun S =>
          FiniteProbability.cylinder S (fun _ => true)) ∪
        (fallback.biUnion fun σ => SparsePerturbation.targetEvent σ b)) ≤
      ((2 * bound + 1 : ℕ) ^ (D - r) : ℝ) * p ^ A +
        (fallback.card : ℝ) * p ^ B := by
  have hcount : certificates.card ≤ (2 * bound + 1) ^ (D - r) :=
    DigitRank.card_le_bounded_integer_form_fiber_rank certificates u hu c
      encode hinj hbounded hforms
  have hcountR : (certificates.card : ℝ) ≤
      ((2 * bound + 1 : ℕ) ^ (D - r) : ℝ) := by exact_mod_cast hcount
  calc
    _ ≤ (certificates.card : ℝ) * p ^ A + (fallback.card : ℝ) * p ^ B :=
      rich_signature_union_bound_of_certificates p hp hp1 b signatures fallback
        certificates hcertificateSize hcertificateCover hfallbackFlips
    _ ≤ ((2 * bound + 1 : ℕ) ^ (D - r) : ℝ) * p ^ A +
        (fallback.card : ℝ) * p ^ B := by
      exact add_le_add (mul_le_mul_of_nonneg_right hcountR (pow_nonneg hp _)) le_rfl

/-- Aggregate a finite union of events by a rank stratification. This is the
probability-side counterpart of the rank-wise progression counts in
`OneNinthCarry`: once each rank bucket has a cardinality budget and each event
in that bucket has its rank-dependent probability bound, no common event
probability is needed. Buckets may overlap; the resulting estimate is still
valid by overcounting. -/
theorem finiteProbability_rankStratified_union_bound
    {Ω α : Type*} [DecidableEq Ω] [DecidableEq α]
    {R : ℕ} (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (signatures : Finset α) (ranked : Fin R → Finset α)
    (events : α → Finset Ω) (countBound eventBound : Fin R → ℝ)
    (hcover : ∀ a ∈ signatures, ∃ r, a ∈ ranked r)
    (hcount : ∀ r, ((ranked r).card : ℝ) ≤ countBound r)
    (hevent : ∀ r a, a ∈ ranked r →
      FiniteProbability.prob w (events a) ≤ eventBound r)
    (hboundNonneg : ∀ r, 0 ≤ eventBound r) :
    FiniteProbability.prob w (signatures.biUnion events) ≤
      ∑ r : Fin R, countBound r * eventBound r := by
  have hsubset : signatures.biUnion events ⊆
      Finset.univ.biUnion (fun r : Fin R => (ranked r).biUnion events) := by
    intro ω hω
    obtain ⟨a, ha, hωa⟩ := Finset.mem_biUnion.mp hω
    obtain ⟨r, har⟩ := hcover a ha
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨a, har, hωa⟩⟩
  calc
    FiniteProbability.prob w (signatures.biUnion events) ≤
        FiniteProbability.prob w
          (Finset.univ.biUnion (fun r : Fin R => (ranked r).biUnion events)) :=
      FiniteProbability.prob_mono hw hsubset
    _ ≤ ∑ r : Fin R,
          FiniteProbability.prob w ((ranked r).biUnion events) :=
      FiniteProbability.prob_biUnion_le hw Finset.univ _
    _ ≤ ∑ r : Fin R, ∑ a ∈ ranked r, FiniteProbability.prob w (events a) :=
      Finset.sum_le_sum fun r _ => FiniteProbability.prob_biUnion_le hw (ranked r) events
    _ ≤ ∑ r : Fin R, ∑ a ∈ ranked r, eventBound r := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro a ha
      exact hevent r a ha
    _ = ∑ r : Fin R, (ranked r).card * eventBound r := by
      congr 1
      funext r
      simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r : Fin R, countBound r * eventBound r := by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_right (hcount r) (hboundNonneg r)

end OAI.QuantitativeVanDerWaerden


