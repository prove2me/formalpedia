-- Prove2me | Definitions.hex_55.hex_03.Def_VSubmissionOAICombinatoricsProgressionColoringCyclicSignatures
-- name    : VSubmissionOAICombinatoricsProgressionColoringCyclicSignatures
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T07:48:11.893029+00:00
-- url     : https://prove2.me/theorems/5503a623-7825-5784-92e2-ce8089df1e82
-- title:
--   Van der Waerden module Submission.OAI.Combinatorics.ProgressionColoring.CyclicSignatures
-- statement:
--   Module `Submission.OAI.Combinatorics.ProgressionColoring.CyclicSignatures` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_6e.hex_56.Def_VSubmissionOAICombinatoricsProgressionColoringPerturbation
import Definitions.hex_cd.hex_9f.Def_VSubmissionOAICombinatoricsProgressionColoringKeyMultiplicity
import Definitions.hex_30.hex_93.Def_VSubmissionOAICombinatoricsProgressionColoringSignatureCounting

namespace OAI

/-!
# Literal signatures of the actual affine cyclic progressions

The family below is defined from the actual centered representative sequence.
Its signatures retain the adaptive mesh's interval identities and the integer
norm band. The label color is fixed before the Bernoulli perturbation.
-/

noncomputable section

universe uU

namespace QuantitativeVanDerWaerden
namespace CyclicColoring

open SparsePerturbation

/-- The designated affine family is the actual nonzero-step family whose
centered representative vectors are affine in the sample index. -/
def affineProgressions (q D dilation k : ℕ) [NeZero (q ^ D)] :
    Finset (CyclicGroup q D × CyclicGroup q D) := by
  classical
  exact (nonzeroProgressions (q ^ D)).filter fun ad =>
    ∃ A B : Vec D, ∀ j : Fin k,
      yRep q D dilation (ad.1 + (j.val : CyclicGroup q D) * ad.2) =
        fun i => A i + (j.val : ℝ) * B i

theorem affineProgressions_subset (q D dilation k : ℕ) [NeZero (q ^ D)] :
    affineProgressions q D dilation k ⊆ nonzeroProgressions (q ^ D) := by
  classical
  exact Finset.filter_subset _ _

@[simp] theorem mem_affineProgressions {q D dilation k : ℕ} [NeZero (q ^ D)]
    (ad : CyclicGroup q D × CyclicGroup q D) :
    ad ∈ affineProgressions q D dilation k ↔ ad.2 ≠ 0 ∧
      ∃ A B : Vec D, ∀ j : Fin k,
        yRep q D dilation (ad.1 + (j.val : CyclicGroup q D) * ad.2) =
          fun i => A i + (j.val : ℝ) * B i := by
  classical
  simp [affineProgressions]

/-- The first-system labels together with the actual second-system boxes. -/
def actualFullLabel {U : Type uU} (mesh : AdaptiveMesh) (q D dilation : ℕ)
    (first : CyclicGroup q D → Fin D → U) (n : CyclicGroup q D) :
    FullLabel D U mesh.Label :=
  (first n, secondBox mesh q D dilation n)

def actualFullLabelWord {U : Type uU} {k : ℕ}
    (mesh : AdaptiveMesh) (q D dilation : ℕ)
    (first : CyclicGroup q D → Fin D → U)
    (ad : CyclicGroup q D × CyclicGroup q D) : Fin k → FullLabel D U mesh.Label :=
  fun j => actualFullLabel mesh q D dilation first
    (ad.1 + (j.val : CyclicGroup q D) * ad.2)

/-- The actual signature count used by the sparse-perturbation budget. Its only
label-count term is the full nonzero-step cyclic label-word image. -/
theorem card_actual_affine_signatures_le {U : Type uU} [DecidableEq U]
    (mesh : AdaptiveMesh) (q D dilation k : ℕ) [NeZero (q ^ D)]
    (first : CyclicGroup q D → Fin D → U)
    (color : FullLabel D U mesh.Label → Bool) :
    ((affineProgressions q D dilation k).image (cyclicSignature (k := k)
      (fun n => color (actualFullLabel mesh q D dilation first n))
      (perturbationKey mesh q D dilation))).card ≤
      ((nonzeroProgressions (q ^ D)).image
        (actualFullLabelWord (k := k) mesh q D dilation first)).card *
        (25 * (k * (D * q ^ 2 + 1) + 1) ^ 8) := by
  classical
  have hcount := card_affine_yRep_fullLabel_signatures_le
    (affineProgressions q D dilation k)
    (actualFullLabelWord (k := k) mesh q D dilation first)
    (fun ad j => ad.1 + (j.val : CyclicGroup q D) * ad.2) color
    (show ∀ ad ∈ affineProgressions q D dilation k, ∃ A B : Vec D, ∀ j : Fin k,
      (fun i => (q : ℝ) * yRep q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2) i) =
          fun i => A i + (j.val : ℝ) * B i from by
      intro ad had
      obtain ⟨A, B, hAB⟩ := ((mem_affineProgressions ad).mp had).2
      refine ⟨fun i => (q : ℝ) * A i, fun i => (q : ℝ) * B i, ?_⟩
      intro j
      funext i
      rw [hAB j]
      ring)
  have hlabels :
      ((affineProgressions q D dilation k).image
        (actualFullLabelWord (k := k) mesh q D dilation first)).card ≤
      ((nonzeroProgressions (q ^ D)).image
        (actualFullLabelWord (k := k) mesh q D dilation first)).card :=
    Finset.card_le_card (Finset.image_subset_image (affineProgressions_subset q D dilation k))
  apply le_trans _ (Nat.mul_le_mul_right _ hlabels)
  simpa +instances +unfoldPartialApp only [cyclicSignature, actualFullLabelWord, actualFullLabel, literalSignature,
    perturbationKey, yGeometricKey, geometricKey, scaledYRep] using hcount

end CyclicColoring
end QuantitativeVanDerWaerden

end

end OAI


