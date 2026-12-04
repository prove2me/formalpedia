-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Gd.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:47:37.020515+00:00
-- url     : https://prove2.me/submissions/4ab3247b-e0e5-4acd-9885-ff255dad69b4

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_f7.hex_86.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubGen
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Theorems.hex_f8.hex_ac.Thm_PositivityTheory_ThKG_Fub_idem_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
variable {n : ℕ}
namespace PositivityTheory.ThKG.Loc.Cone
namespace Gd
theorem _root_.solution {a b : AF F} (ha : Gd a) (hb : Gd b) (h : a * b = 0) : Gd (a + b) := by
  refine ⟨idem_add ha.1 hb.1 h, ?_⟩
  have h' : a.1 * b.1 = 0 := congrArg Prod.fst h
  show a.1 + b.1 = 0 ∨ a.1 + b.1 = 1
  rcases ha.2 with e | e
  · rw [e, zero_add]; exact hb.2
  · rw [e, one_mul] at h'; rw [e, h', add_zero]; exact Or.inr rfl
end Gd
end PositivityTheory.ThKG.Loc.Cone
