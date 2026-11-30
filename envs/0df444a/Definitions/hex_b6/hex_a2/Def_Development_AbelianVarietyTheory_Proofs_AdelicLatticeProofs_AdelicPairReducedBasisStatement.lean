-- Prove2me | Definitions.hex_b6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AdelicPairReducedBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AdelicPairReducedBasisStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:04:22.722636+00:00
-- url     : https://prove2.me/theorems/b6a2f471-784d-5564-a259-d4a86a86a736
-- title:
--   Adelic Pair Reduced Basis Statement
-- statement:
--   Definitions and structural lemmas for Adelic Pair Reduced Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/AdelicPairReducedBasisStatement.lean

import Mathlib
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AdelicPairReducedBasis
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain


