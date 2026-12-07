-- Prove2me | Definitions.hex_fc.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_DeltaProd
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_DeltaProd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:38:48.892827+00:00
-- url     : https://prove2.me/theorems/fcaaacd3-f9ec-5d56-85ff-2f3ef050fe6e
-- title:
--   Delta Prod
-- statement:
--   Definitions and structural lemmas for Delta Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/WeightRankUnits/DeltaProd.lean

import Definitions.hex_9a.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_DeltaProdAlt
import Definitions.hex_60.hex_07.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_DeltaLoc
import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_MuProd
import Definitions.hex_15.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_AbsProd
import Definitions.hex_34.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_Regroup
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


