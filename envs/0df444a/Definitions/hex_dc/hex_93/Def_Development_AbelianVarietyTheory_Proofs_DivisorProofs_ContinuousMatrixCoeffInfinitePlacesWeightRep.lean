-- Prove2me | Definitions.hex_dc.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatrixCoeffInfinitePlacesWeightRep
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatrixCoeffInfinitePlacesWeightRep
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T05:28:13.74674+00:00
-- url     : https://prove2.me/theorems/dc93a5ee-c52d-5302-8092-63ef6e4d3fbb
-- title:
--   Continuous Matrix Coeff Infinite Places Weight Rep
-- statement:
--   Definitions and structural lemmas for Continuous Matrix Coeff Infinite Places Weight Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousMatrixCoeffInfinitePlacesWeightRep.lean

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_5f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwiningGlOfUnitary
import Definitions.hex_20.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutRepOfVecFun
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.BCT.TrKer
end GlobalTheory.BCT.TrKer


