-- Prove2me | Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspOnTranslCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspOnTranslCompact
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:20:55.904488+00:00
-- url     : https://prove2.me/theorems/8f7b62d3-7877-5e5b-8043-abc68cecb701
-- title:
--   Is Cusp On Transl Compact
-- statement:
--   Definitions and structural lemmas for Is Cusp On Transl Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspOnTranslCompact.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConjMaxCompact
import Definitions.hex_37.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFiniteTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU


