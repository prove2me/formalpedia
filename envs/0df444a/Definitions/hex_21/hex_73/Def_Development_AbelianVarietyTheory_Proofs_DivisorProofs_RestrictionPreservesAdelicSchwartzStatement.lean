-- Prove2me | Definitions.hex_21.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionPreservesAdelicSchwartzStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionPreservesAdelicSchwartzStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:16:47.964226+00:00
-- url     : https://prove2.me/theorems/21738e53-3ef5-58a7-ad7d-5a563e83be01
-- title:
--   Restriction Preserves Adelic Schwartz Statement
-- statement:
--   Definitions and structural lemmas for Restriction Preserves Adelic Schwartz Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictionPreservesAdelicSchwartzStatement.lean

import Mathlib
import Definitions.hex_f0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionPreservesAdelicSchwartz
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv


