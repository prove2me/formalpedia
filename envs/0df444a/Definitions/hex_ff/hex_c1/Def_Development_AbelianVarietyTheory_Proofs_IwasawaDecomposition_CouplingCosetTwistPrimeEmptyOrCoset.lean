-- Prove2me | Definitions.hex_ff.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetTwistPrimeEmptyOrCoset
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetTwistPrimeEmptyOrCoset
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T22:11:26.651344+00:00
-- url     : https://prove2.me/theorems/ffc14fbd-86ac-5f51-9b96-cb3d120ccb17
-- title:
--   Coupling Coset Twist Prime Empty Or Coset
-- statement:
--   Definitions and structural lemmas for Coupling Coset Twist Prime Empty Or Coset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CouplingCosetTwistPrimeEmptyOrCoset.lean

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_21.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfPow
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
namespace GlobalTheory.Mem.Col2.ChEx
end GlobalTheory.Mem.Col2.ChEx


