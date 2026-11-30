-- Prove2me | solution 1 for GlobalTheory.CMTypePlaces.places_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:07:18.368518+00:00
-- url     : https://prove2.me/submissions/260fa45b-9dce-486a-bc02-bb64fa3c3b34

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Theorems.hex_2c.hex_5e.Thm_GlobalTheory_CMTypePlaces_mk_tauE_bijective
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CMTypePlaces
open NumberField
namespace GlobalTheory.CMTypePlaces
theorem _root_.solution : ∀ D : D7, Function.Bijective fun τ : D.what₂.Tau => NumberField.InfinitePlace.mk ((tauE D τ).comp (algebraMap D.host.F D.host.E)) := by
  intro D
  haveI := D.host.isCMField_hostE
  exact (IsCMField.equivInfinitePlace D.host.E).bijective.comp (mk_tauE_bijective D)
end GlobalTheory.CMTypePlaces
