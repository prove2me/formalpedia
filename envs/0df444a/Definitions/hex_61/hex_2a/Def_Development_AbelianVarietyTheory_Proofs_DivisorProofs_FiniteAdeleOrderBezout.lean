-- Prove2me | Definitions.hex_61.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleOrderBezout
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleOrderBezout
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:24:21.886524+00:00
-- url     : https://prove2.me/theorems/612a7ae4-5b15-5422-bf0b-4169c8caca3b
-- title:
--   Finite Adele Order Bezout
-- statement:
--   Definitions and structural lemmas for Finite Adele Order Bezout, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleOrderBezout.lean

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
namespace GlobalTheory.AdeleRing
end GlobalTheory.AdeleRing


