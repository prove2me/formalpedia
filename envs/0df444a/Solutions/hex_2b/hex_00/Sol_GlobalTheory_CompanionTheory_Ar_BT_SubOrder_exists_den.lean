-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.SubOrder.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:04:20.571243+00:00
-- url     : https://prove2.me/submissions/7d98ec5b-3378-461c-a8cd-06f65d129bd3

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_28.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegularStatement
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Theorems.hex_ba.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_BT_SubOrder_regularAt_mul
import Theorems.hex_7c.hex_65.Thm_GlobalTheory_T_exists_denominator_regular
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.SubOrder
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.SubOrder
theorem _root_.solution [Finite T] (Γ : QFGroup R T) {U : Γ.G.left.Opens} (hc : IsCompact (U : Set Γ.G.left))
    (f : T → FractionRing R) : ∃ d : R, d ≠ 0 ∧ ∀ g ∈ U, Γ.RegularAt (fun t => algebraMap R _ d * f t) g := by
  suffices H : ∃ d : R, d ≠ 0 ∧ ∀ g ∈ (U : Set Γ.G.left), Γ.RegularAt (fun t => algebraMap R _ d * f t) g from H
  refine hc.induction_on (p := fun S => ∃ d : R, d ≠ 0 ∧ ∀ g ∈ S, Γ.RegularAt (fun t => algebraMap R _ d * f t) g)
    ⟨1, one_ne_zero, by simp⟩ ?_ ?_ ?_
  · rintro S S' hS ⟨d, hd, h⟩
    exact ⟨d, hd, fun g hg => h g (hS hg)⟩
  · rintro S S' ⟨d, hd, h⟩ ⟨d', hd', h'⟩
    refine ⟨d * d', mul_ne_zero hd hd', ?_⟩
    rintro g (hg | hg)
    · have := regularAt_mul Γ d' (h g hg)
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
    · have := regularAt_mul Γ d (h' g hg)
      simpa [mul_assoc, mul_comm, mul_left_comm] using this
  · intro g _
    obtain ⟨d, hd, V, hg, s, hs⟩ := GlobalTheory.T.exists_denominator_regular R T Γ f g
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hg), d, hd, fun g' hg' => ⟨V, hg', s, hs⟩⟩
end GlobalTheory.CompanionTheory.Ar.BT.SubOrder
