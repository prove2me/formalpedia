-- Prove2me | solution 2 for GlobalTheory.LocOver.MoveTerm.zhat_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:11.156121+00:00
-- url     : https://prove2.me/submissions/dfa004de-7b54-418e-9df6-4e03a40a2066

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_9f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsTermLocalTermMoveOfIsometry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.MoveTerm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable (H : HermSp M V)
namespace GlobalTheory.LocOver.MoveTerm
theorem _root_.solution {g : V ≃ₗ[E] V} (hg : IsUnitary H g) {r : ℕ} (f f' : Fin (r + 1) → V) :
    H.Zhat (fun a => g (f a)) (fun b => g (f' b)) = H.Zhat f f' := by
  ext a b
  exact hg _ _
end GlobalTheory.LocOver.MoveTerm
