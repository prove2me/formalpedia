-- Prove2me | solution 1 for GlobalTheory.DimPartsCompare.DimPartsAny.first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:43:10.300542+00:00
-- url     : https://prove2.me/submissions/aa72d578-b0f0-4e29-8ac0-84d6acb9cb28

import Mathlib
import Definitions.hex_f5.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LinearCoefficientData
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_df.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToPartFrob
import Definitions.hex_6b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsSemisimpleParameterGLFiniteFieldStatement
import Definitions.hex_46.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquarefreeMonicPolyLabelsSemisimpleParameterStatement
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameLabelsOfGenerator
import Definitions.hex_91.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicCharacterEqProdSuperdiagonalSum
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicShapeIntegralWeightGoodEmbedding
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_5a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaLSeriesWeightsOfGreenCuspidalParametrisatio
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TameGeneratorWindow
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Theorems.hex_6e.hex_a1.Thm_GlobalTheory_DimPartsCompare_idx_eq_of_mem
import Theorems.hex_97.hex_67.Thm_GlobalTheory_DimPartsCompare_dimPartsAt_iff
import Theorems.hex_78.hex_7c.Thm_GlobalTheory_DimPartsCompare_eq_cPl_of_isConjPl
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf LevelP P0)
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SumWCompare
open scoped TensorProduct
open GlobalTheory GlobalTheory.DimPartsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}
variable {Pg : Finset (Pl D.host.E)}
namespace GlobalTheory.DimPartsCompare
namespace DimPartsAny
theorem _root_.solution (H : DimPartsAny) : LinearCoefficientData.DimParts := by
  intro D h1 h2 Pg h ψ hψ
  refine (dimPartsAt_iff h _).2 (H D h1 h2 Pg ?_ (idxEquiv h) _ ψ hψ)
  intro PP hP PP' hP' hc
  obtain ⟨⟨k, v⟩, rfl⟩ := (h PP).1 hP
  obtain ⟨⟨k', v'⟩, rfl⟩ := (h PP').1 hP'
  have e := eq_cPl_of_isConjPl hc
  have hg : ((D.host.g k' : ℕ) : 𝓞 D.host.E) ∈ (D.naut.plGw k v).asIdeal := by
    rw [e, mem_cPl, map_natCast]; exact g_mem_plGw k' v'
  obtain rfl := idx_eq_of_mem hg (g_mem_plGw k v)
  exact plGw_ne_cPl _ v v' e
end DimPartsAny
end GlobalTheory.DimPartsCompare
