-- Prove2me | Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:30:11.009309+00:00
-- url     : https://prove2.me/theorems/d9b1fb28-6ac5-5697-9bf2-9b66d2ef531d
-- title:
--   Derived And Cover Triples
-- statement:
--   Definitions and structural lemmas for Derived And Cover Triples, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/OrderReduction/DerivedAndCoverTriples.lean

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_0f.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_DisjointUnionOfOpens
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_cb.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_OrderReductionAlgorithm
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open scoped Classical
namespace FunctorialResolution.EmbeddedResolution
namespace MaxContactCoverData
noncomputable def balancedTunedIdeal (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) : T.scheme.IdealSheafData :=
  @balancedTunedSheaf T.base _ _ T.scheme T.structMap hv.locallyOfFiniteType T.ideal T.mult
abbrev tunedMult (T : MarkedIdealWithBoundary.{u}) : ℕ := tuningExponent T.mult
noncomputable def chosenCoverData (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    MaxContactReduction.FiniteOpenCoverWithIdeals T :=
  MaxContactReduction.maxContactCover T hv.locallyOfFiniteType (balancedTunedIdeal T hv) (tunedMult T)
@[reducible] noncomputable def coverMap (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    (chosenCoverData T hv).disjointUnion ⟶ T.scheme :=
  (chosenCoverData T hv).disjointUnionMap
theorem coverMap_eq_sigmaOpensDesc (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    coverMap T hv = sigmaOpensDesc T.scheme (chosenCoverData T hv).opens := rfl
theorem etale_coverMap_of_isAdmissible (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    Etale (coverMap T hv) := by
  rw [coverMap_eq_sigmaOpensDesc]
  exact etale_sigmaOpensDesc T.scheme (chosenCoverData T hv).opens
instance instEtaleCoverMap (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    Etale (coverMap T hv) :=
  etale_coverMap_of_isAdmissible T hv
theorem smooth_coverMap_of_isAdmissible (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    AlgebraicGeometry.Smooth (coverMap T hv) := by
  have : Etale (coverMap T hv) := etale_coverMap_of_isAdmissible T hv
  infer_instance
instance instSmoothCoverMap (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    AlgebraicGeometry.Smooth (coverMap T hv) :=
  smooth_coverMap_of_isAdmissible T hv
theorem flat_coverMap_of_isAdmissible (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    AlgebraicGeometry.Flat (coverMap T hv) := by
  have : Etale (coverMap T hv) := etale_coverMap_of_isAdmissible T hv
  infer_instance
instance instFlatCoverMap (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    AlgebraicGeometry.Flat (coverMap T hv) :=
  flat_coverMap_of_isAdmissible T hv
theorem locallyOfFiniteType_coverMap (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    LocallyOfFiniteType (coverMap T hv) := by
  rw [coverMap_eq_sigmaOpensDesc]
  exact locallyOfFiniteType_sigmaOpensDesc T.scheme (chosenCoverData T hv).opens
instance instLocallyOfFiniteTypeCoverMap (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    LocallyOfFiniteType (coverMap T hv) :=
  locallyOfFiniteType_coverMap T hv
@[reducible] noncomputable def coverMaxContactIdeal (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) :
    (chosenCoverData T hv).disjointUnion.IdealSheafData :=
  (chosenCoverData T hv).iInfImageIdeal
noncomputable def coverTriple (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) : MarkedIdealWithBoundary.{u} :=
  (chosenCoverData T hv).markedTriple (balancedTunedIdeal T hv) (tunedMult T)
noncomputable def coverMarkedBlowupData (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible) (hinv : ComapIsoInvariance.{u})
    (rc : ∀ S : MarkedIdealWithBoundary.{u}, S.krullDimSucc ≤ T.krullDimSucc → ℕ → S.SequenceOfBlowups) :
    MarkedBlowupSequenceData (coverTriple T hv).structMap (coverTriple T hv).ideal
      (coverTriple T hv).mult (coverTriple T hv).boundary :=
  MaxContactReduction.reduceAlongHypersurface hinv T rc (coverTriple T hv) (coverMaxContactIdeal T hv)
section
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
end
noncomputable def derivedTriple (S : MarkedIdealWithBoundary.{u})
    (s : MarkedBlowupSequenceData S.structMap S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.structMap))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : MarkedIdealWithBoundary.{u} :=
  MaxContactReduction.tunedTriple S s hft extra keep
end MaxContactCoverData
end FunctorialResolution.EmbeddedResolution


