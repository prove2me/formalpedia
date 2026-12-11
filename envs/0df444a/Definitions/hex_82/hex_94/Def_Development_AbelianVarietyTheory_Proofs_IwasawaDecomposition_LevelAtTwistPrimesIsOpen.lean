-- Prove2me | Definitions.hex_82.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelAtTwistPrimesIsOpen
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelAtTwistPrimesIsOpen
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T22:23:43.910962+00:00
-- url     : https://prove2.me/theorems/8294158e-2a63-512a-afe6-6c2e1e7451ad
-- title:
--   Level At Twist Primes Is Open
-- statement:
--   Definitions and structural lemmas for Level At Twist Primes Is Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelAtTwistPrimesIsOpen.lean

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_04.hex_da.Def_Formalism_LocalToGlobal_Columns_ThetaOpenTwLevQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.ChEx
end GlobalTheory.Mem.Col2.ChEx


