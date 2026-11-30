-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhFarReg.ChainAdj.ip_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:56:41.000727+00:00
-- url     : https://prove2.me/submissions/6f904fa2-1eca-4494-9803-3ba89aa727d7

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_1c.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionUnitaryAdjoint
import Theorems.hex_41.hex_db.Thm_CompanionTheory_D_LK_Car_ann_apply
import Theorems.hex_36.hex_90.Thm_CompanionTheory_D_LK_Car_cre_apply
import Theorems.hex_83.hex_e7.Thm_CompanionTheory_D_LK_Car_sg_erase
import Theorems.hex_2b.hex_2e.Thm_CompanionTheory_D_LK_Car_tw_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin sg)
open CompanionTheory.D.LK.Car (ann_apply cre_apply sg_erase tw_self)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhFarReg GlobalTheory.CompanionTheory.RgExhFarReg.ChainAdj
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RgExhFarReg.ChainAdj
theorem _root_.solution {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ V} (hU : KUnit ε E) {p q : Fin n}
    (h : ε p = ε q) (x z : Cn n V) : ip (lift n (E p q) x) z = ip x (lift n (E q p) z) :=
  Finset.sum_congr rfl fun A _ => hU p q h (x A) (z A)
end GlobalTheory.CompanionTheory.RgExhFarReg.ChainAdj
