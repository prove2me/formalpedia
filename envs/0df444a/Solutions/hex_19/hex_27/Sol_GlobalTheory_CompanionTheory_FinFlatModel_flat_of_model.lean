-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinFlatModel.flat_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:38:17.186362+00:00
-- url     : https://prove2.me/submissions/26087438-7dc8-4a0d-998b-3e1eb4d51ecb

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_c1.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteSchemeMapFromSpecialFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinFlatModel
open IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.FinFlatModel
theorem _root_.solution {P : Type} [CommRing P] [Algebra R P]
    (X : Over (Spec (CommRingCat.of R))) (hX : Flat X.hom)
    (i : X.left ≅ Spec (CommRingCat.of P))
    (hi : X.hom = i.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R P))) :
    Module.Flat R P := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap R P)) = i.inv ≫ X.hom := by simp [hi]
  have h' : Flat (Spec.map (CommRingCat.ofHom (algebraMap R P))) := by
    rw [h]
    infer_instance
  exact RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp h')
end GlobalTheory.CompanionTheory.FinFlatModel
