-- Prove2me | solution 1 for P2M_GlobalTheory_T_isClosed_unip__b0e5507c5f67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:14:21.085178+00:00
-- url     : https://prove2.me/submissions/172613b2-fc9a-4e33-b3c3-28413115727f

import Mathlib
import Definitions.hex_35.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnip
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_8a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnipStatement
import Theorems.hex_f4.hex_bd.Thm_GlobalTheory_ThK_UnipClosed_isClosed_unip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d d₁ : ℕ) (W : Spc F E d) (H' : Plane E d d₁), IsClosed ((unip σ W H' : Subgroup (UA σ W.J)) : Set (UA σ W.J)) := by
  first | exact @GlobalTheory.ThK.UnipClosed.isClosed_unip | exact GlobalTheory.ThK.UnipClosed.isClosed_unip | (intros; apply GlobalTheory.ThK.UnipClosed.isClosed_unip <;> assumption)
end _root_.GlobalTheory.T
