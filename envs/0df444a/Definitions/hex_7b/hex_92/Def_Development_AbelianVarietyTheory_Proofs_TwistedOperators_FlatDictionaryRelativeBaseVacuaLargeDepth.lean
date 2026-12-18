-- Prove2me | Definitions.hex_7b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatDictionaryRelativeBaseVacuaLargeDepth
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatDictionaryRelativeBaseVacuaLargeDepth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:32:45.793942+00:00
-- url     : https://prove2.me/theorems/7b92ba04-668b-510c-811b-5228ebbec8d8
-- title:
--   Flat Dictionary Relative Base Vacua Large Depth
-- statement:
--   Definitions and structural lemmas for Flat Dictionary Relative Base Vacua Large Depth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlatDictionaryRelativeBaseVacuaLargeDepth.lean

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceAtIff
import Definitions.hex_98.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorSumProdLocalPureTensorsStatement
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalPureTensorProductExpansionAllPlacesStatement
import Definitions.hex_0a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestCombinationDependsOnProductFunctionStatement
import Definitions.hex_5c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedVacuaAreRealDatumLargeDepthStatement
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
namespace GlobalTheory.LocAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
end GlobalTheory.LocAsm
end


