-- Prove2me | Definitions.hex_54.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGridDatumPureTensorVacuaAE
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGridDatumPureTensorVacuaAE
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:35:30.603717+00:00
-- url     : https://prove2.me/theorems/54f6a08b-01a2-5e22-a91d-419d4b29b9e6
-- title:
--   Exists Grid Datum Pure Tensor Vacua AE
-- statement:
--   Definitions and structural lemmas for Exists Grid Datum Pure Tensor Vacua AE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGridDatumPureTensorVacuaAE.lean

import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_cc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPureTensorSumDatumRouteThroughSmallVertexStatement
import Definitions.hex_10.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeVacuumUniqueUpToScalarStatement
import Definitions.hex_bb.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAddCharUnramifiedOfSplitsCompletelyAbovePlaStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open ValuativeRel
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.SmallDatumVac
end GlobalTheory.SmallDatumVac


