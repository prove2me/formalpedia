-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.valAt_pullSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:57:57.910424+00:00
-- url     : https://prove2.me/submissions/25686964-9b2a-440d-b7ad-7ba6aa687ea7

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_c1.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_BT_ValEmb_valAt_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] {X : Scheme.{0}} (j : X ⟶ Spec (CommRingCat.of A))
    (x : Spec (CommRingCat.of B) ⟶ X) (f : A) : valAt x ⊤ le_top (pullSec j f) = valSpec (x ≫ j) f :=
  ValEmb.valAt_pull j x (Spec.preimage (x ≫ j)).hom (Spec.map_preimage _).symm f
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
