-- Prove2me | Definitions.hex_25.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseLb2Rows
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EnlargedBaseLb2Rows
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T13:37:20.664518+00:00
-- url     : https://prove2.me/theorems/25b517ba-d9c4-5f59-b97d-5603802ab345
-- title:
--   Enlarged Base Lb2 Rows
-- statement:
--   Definitions and structural lemmas for Enlarged Base Lb2 Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EnlargedBaseLb2Rows.lean

import Mathlib
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StrictHenselianAcyclic
import Definitions.hex_6b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnlocalizedSaturatedState
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_12.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaPsi
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSameData
import Definitions.hex_e3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelCharacterEqProdSuperdiagonalSum
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EigenCompatibleOfBadSet
import Definitions.hex_73.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDescentMapNonzeroOfSmallFieldFormStatement
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNatCastNotMem
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_2c.hex_03.Def_Development_AutomorphicArithmetic_UnitTensorPairings_HeckeEigenspaceDescentOfEquivariantEquiv
import Definitions.hex_0d.hex_52.Def_Development_AutomorphicArithmetic_UnitTensorPairings_GaloisRepTransportOfCopyAll
import Definitions.hex_94.hex_4a.Def_Development_AutomorphicArithmetic_UnitTensorPairings_SidePlaceExistsOfCopyAll
import Definitions.hex_05.hex_eb.Def_Development_AutomorphicArithmetic_UnitTensorPairings_NonemptyCoefficientRingDataOfIsomorphicCMDatum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.HeightCounting GlobalTheory.TwInputs.Move GlobalTheory.HeightCounting.SideCopy
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.HeightCounting.SideCopy.Restage
set_option maxHeartbeats 1000000
variable {D D' : D7} {ι : D.what₂.LL →+* D'.what₂.LL} {e : ↥D'.LL0 ≃+* ↥D.LL0}
end GlobalTheory.HeightCounting.SideCopy.Restage
end
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeightCounting.SideCopy.Restage
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
section State
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {K : Ctx} {B : Base} {f : Top.Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w}
end State
end GlobalTheory.HeightCounting.SideCopy.Restage


