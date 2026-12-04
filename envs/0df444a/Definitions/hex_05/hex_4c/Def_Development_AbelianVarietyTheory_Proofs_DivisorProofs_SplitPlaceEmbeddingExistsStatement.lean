-- Prove2me | Definitions.hex_05.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceEmbeddingExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceEmbeddingExistsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:41:29.337636+00:00
-- url     : https://prove2.me/theorems/054c48d5-adf3-5339-be75-b138ead345cd
-- title:
--   Split Place Embedding Exists Statement
-- statement:
--   Definitions and structural lemmas for Split Place Embedding Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceEmbeddingExistsStatement.lean

import Mathlib
import Definitions.hex_ca.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceEmbeddingExists
import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Filter Topology


