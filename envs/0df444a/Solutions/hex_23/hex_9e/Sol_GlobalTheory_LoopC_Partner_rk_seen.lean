-- Prove2me | solution 1 for GlobalTheory.LoopC.Partner.rk_seen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:37:35.718778+00:00
-- url     : https://prove2.me/submissions/cd4d94fb-a7ed-44a0-847f-50edce18b7b9

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteLatticeDiscriminantModuleCardDetSq
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
import Definitions.hex_a5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPartnerLift
import Theorems.hex_0f.hex_dc.Thm_GlobalTheory_LoopC_Partner_span_seen
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Partner
open Formalism.MainNotions.S.Cnt GlobalTheory.Mass
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Λ : LatV D}
namespace GlobalTheory.LoopC.Partner
theorem _root_.solution {T : D.host.E} (F : Fg D T) (hΛ : Submodule.IsLattice D.host.E Λ) (hW : WHyp D F (Wsp D))
    (H : Submodule D.host.E (hS D).V) (hH : H ≤ orth (hS D) (Xplus F)) (hHX : H ⊓ Xsp F = ⊥) :
    rkW D (seen D F (Λ ⊓ toO (hS D) H)) = finrank D.host.E H := by
  have hm : 0 < D.R.m := lt_of_lt_of_le (by norm_num) D.R.two_le_m
  have hinj : Function.Injective (D.sp.iXY 0) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    refine (Submodule.mem_bot _).2 ((D.sp.X 0).nondeg.2 x (fun y => ?_))
    rw [← D.sp.iXY_isom 0 hm y x, LinearMap.mem_ker.1 hx, map_zero]
  rw [rkW, span_seen F hΛ, (Submodule.equivMapOfInjective (D.sp.iXY 0) hinj _).finrank_eq, Submodule.map_comap_eq]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Wsp D) (H ⊔ Xsp F)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq H (Xsp F)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (Wsp D) (Xsp F)
  have e : Wsp D ⊔ (H ⊔ Xsp F) = Wsp D ⊔ Xsp F := by
    refine le_antisymm (sup_le le_sup_left (sup_le ?_ le_sup_right)) (sup_le_sup_left le_sup_right _)
    rwa [hW.1]
  rw [e] at h1
  rw [hHX, finrank_bot] at h2
  rw [hW.2.1, finrank_bot] at h3
  change finrank D.host.E (Wsp D ⊓ (H ⊔ Xsp F) : Submodule D.host.E (hS D).V) = _
  omega
end GlobalTheory.LoopC.Partner
