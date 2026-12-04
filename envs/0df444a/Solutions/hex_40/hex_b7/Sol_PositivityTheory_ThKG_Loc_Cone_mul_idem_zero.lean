-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.mul_idem_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:03:53.715158+00:00
-- url     : https://prove2.me/submissions/09c47f00-1752-4136-9131-947dfaf6f700

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_f7.hex_86.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubGen
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Theorems.hex_0c.hex_86.Thm_PositivityTheory_ThKG_Loc_Cone_af_ext_k
import Theorems.hex_8a.hex_3c.Thm_PositivityTheory_ThKG_Loc_Cone_evFin_idem_ne_k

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
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {v : Pl F} {u : AF F} (h : evFin F v u = 0) : u * idem F v = 0 :=
  af_ext_k (mul_zero u.1) fun w => by
    rw [map_mul, map_zero]
    by_cases e : w = v
    · subst e; rw [h, zero_mul]
    · rw [evFin_idem_ne_k e, mul_zero]
end PositivityTheory.ThKG.Loc.Cone
