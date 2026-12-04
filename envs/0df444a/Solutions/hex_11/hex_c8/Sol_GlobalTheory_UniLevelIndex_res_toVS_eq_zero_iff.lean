-- Prove2me | solution 1 for GlobalTheory.UniLevelIndex.res_toVS_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:39.985725+00:00
-- url     : https://prove2.me/submissions/03c762fd-20ed-48ed-b175-ad836914e5ad

import Mathlib
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_d1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecomposition
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCardIndexRanks
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelIndexLevelUnipotentCoprimePrime
import Theorems.hex_61.hex_97.Thm_P2M_GlobalTheory_UniLevelIndex_residue_eq_zero_iff__9af7069b6803

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.L2
open Formalism.AUTREP (GAf)
noncomputable section
open GlobalTheory GlobalTheory.UniLevelIndex
open IsDedekindDomain.HeightOneSpectrum
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => NumberField.maximalRealSubfield L
variable (v : HeightOneSpectrum (𝓞 (NumberField.maximalRealSubfield L)))
namespace GlobalTheory.UniLevelIndex
theorem _root_.solution (x : (v.adicCompletionIntegers L⁺).toSubring) :
    IsLocalRing.residue (v.adicCompletionIntegers L⁺) (toVS v x) = 0 ↔ Valued.v (x : v.adicCompletion L⁺) < 1 :=
  residue_eq_zero_iff' v (toVS v x)
end GlobalTheory.UniLevelIndex
