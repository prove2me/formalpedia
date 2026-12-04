-- Prove2me | solution 1 for GlobalTheory.SphNonSplit.split_of_over_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:48:45.102204+00:00
-- url     : https://prove2.me/submissions/6e323594-2b70-4c53-99d7-749c2b224eb0

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f9.hex_81.Def_Formalism_LocalToGlobal_GaloisLevelStructure_LevelQ
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_6c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfIsConjPl
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AgreementAtAlmostAllSplitPrimes
import Definitions.hex_ea.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedVectorOfMemIsotypicComponentStatement
import Definitions.hex_8a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyPolarized
import Theorems.hex_a6.hex_60.Thm_GlobalTheory_ConjugatePlaceSplitting_isSplitPl_of_isConjPl
import Theorems.hex_10.hex_ad.Thm_GlobalTheory_FixedPlaceSplit_isSplitPl_plGw
import Theorems.hex_82.hex_1c.Thm_GlobalTheory_TypePlaceCover_place_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.SphNonSplit
namespace GlobalTheory.SphNonSplit
theorem _root_.solution (D : D7) (k : Fin 2) {w : PlE D.host} (hw : w ∈ placesOver D.host.E (D.host.g k)) :
    IsSplitPl D.host w := by
  obtain ⟨u, h | h⟩ := GlobalTheory.TypePlaceCover.place_cover D k w hw
  · rw [h]; exact GlobalTheory.FixedPlaceSplit.isSplitPl_plGw D k u
  · exact GlobalTheory.ConjugatePlaceSplitting.isSplitPl_of_isConjPl (GlobalTheory.FixedPlaceSplit.isSplitPl_plGw D k u) h
end GlobalTheory.SphNonSplit
