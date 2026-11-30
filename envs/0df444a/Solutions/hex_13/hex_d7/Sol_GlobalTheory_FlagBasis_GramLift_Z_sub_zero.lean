-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.Z_sub_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:57:04.876584+00:00
-- url     : https://prove2.me/submissions/b9a80c08-1dca-458e-9d48-d0515eb126be

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation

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
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst) (g : ℕ)
namespace GlobalTheory.FlagBasis.GramLift
theorem _root_.solution {a : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)} (h : ZMod' I g a) : ZMod' I g (a - 0) := by rwa [sub_zero]
end GlobalTheory.FlagBasis.GramLift
