-- Prove2me | Definitions.hex_f5.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_InjMat
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GL4HoweTheory_InjMat
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:12:46.897709+00:00
-- url     : https://prove2.me/theorems/f5760f06-1923-5123-b1aa-6e6eddc8c82d
-- title:
--   Inj Mat
-- statement:
--   Definitions and structural lemmas for Inj Mat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GL4HoweTheory/InjMat.lean

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
namespace UpperTheory.V.Z.Tf.L4
variable {E : Type} [Field E] [ValuativeRel E] {n : ℕ} {r s t : ValueGroupWithZero E} {A B M N : Matrix (Fin n) (Fin n) E}
def Bd (s : ValueGroupWithZero E) (M : Matrix (Fin n) (Fin n) E) : Prop := ∀ i j, valuation E (M i j) ≤ s
variable (E n) in

def Js : Matrix (Fin n) (Fin n) E := Matrix.of fun i j => if (i : ℕ) = j + 1 then 1 else 0
section Local
variable [TopologicalSpace E] [IsNonarchimedeanLocalField E]
end Local
end UpperTheory.V.Z.Tf.L4


