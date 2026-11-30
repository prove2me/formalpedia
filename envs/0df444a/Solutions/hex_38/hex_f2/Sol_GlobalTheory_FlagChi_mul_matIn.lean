-- Prove2me | solution 1 for GlobalTheory.FlagChi.mul_matIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:57:20.499078+00:00
-- url     : https://prove2.me/submissions/2997e18d-644e-49fa-9fe9-e28b2791313b

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_5a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterArgumentCongrRootEntrySumMod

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
open GlobalTheory GlobalTheory.FlagChi
open Formalism.L2.SG.Pf.unitaryCongruence
namespace GlobalTheory.FlagChi
theorem _root_.solution (I : AutInst) (β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) (x : I.Gf) :
    (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) * matIn I β x =
      I.fmat x * (β : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) := by
  unfold matIn
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  group
end GlobalTheory.FlagChi
