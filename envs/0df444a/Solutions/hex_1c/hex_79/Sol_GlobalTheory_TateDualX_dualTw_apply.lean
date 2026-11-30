-- Prove2me | solution 1 for GlobalTheory.TateDualX.dualTw_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:18:33.923215+00:00
-- url     : https://prove2.me/submissions/42e160e2-3d20-427e-9168-59539960916c

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_87.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsUEqCycLL
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousLoc
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTateDualLocalGaloisRepAtPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.TateDualX
variable {G : Type} [Group G] {LL : Type} [Field LL] {k : ℕ} {V : Type} [AddCommGroup V] [Module LL V]
namespace GlobalTheory.TateDualX
theorem _root_.solution (c : G →* LLˣ) (M : G →* Matrix (Fin k) (Fin k) LL) (g : G) :
    dualTw c M g = ((c g : LLˣ) : LL) • (M g⁻¹).transpose := rfl
end GlobalTheory.TateDualX
