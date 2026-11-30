-- Prove2me | Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T19:36:05.577581+00:00
-- url     : https://prove2.me/theorems/2ea92a05-f454-5b5f-a1c7-2e25dbe9aed7
-- title:
--   Flag Basis Lift Gram Signed Permutation
-- statement:
--   Definitions and structural lemmas for Flag Basis Lift Gram Signed Permutation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
section
variable (I : AutInst) (g : ℕ)
end
section
variable {R : Type} [CommRing R] {n ρ k : ℕ} {i j : Fin n}
end
section
variable {I : AutInst} {g : ℕ} {ρ k : ℕ} {e0 f0 : Fin ρ → VA I} {z0 : VA I} {bw bwd : Fin k → VA I} {ew : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)}
end
end GlobalTheory.FlagBasis.GramLift
end


