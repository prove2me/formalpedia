-- Prove2me | Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFockFormPureTensorProperties
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFockFormPureTensorProperties
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:33:57.065731+00:00
-- url     : https://prove2.me/theorems/01f05ef6-9da8-4e12-9d7c-b2c872e1ff19
-- title:
--   Normalized Fock Form Pure Tensor Properties
-- statement:
--   Definitions and structural lemmas for Normalized Fock Form Pure Tensor Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalizedFockFormPureTensorProperties.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
namespace GlobalTheory.FockTen
end GlobalTheory.FockTen


