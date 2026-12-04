-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.NOf.Hc_blkQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:17:31.50587+00:00
-- url     : https://prove2.me/submissions/f2934106-3bfa-4a13-b395-9740ba2143f0

import Mathlib
import Definitions.hex_0a.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MapInv
import Definitions.hex_d1.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GpHerm
import Theorems.hex_d3.hex_88.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Xc_blkQ
import Theorems.hex_67.hex_42.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Gc_blkQ
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_5a.hex_03.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_emb_star
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_1f.hex_d6.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_NOf_map_inv__48bc7baef969
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.NcReal.JX.NOf
theorem _root_.solution (X0 : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E) (xs : Fin D.R.rS → (VS D).V)
    (M : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E)
    (hup : ∀ b a : Fin D.R.rS, a < b → X0 b a = 0) (hd : ∀ a, X0 a a = 1) (hW : ∀ b, InW X (xs b))
    (v : InfinitePlace X.B.I.F) :
    Hc X u (blkQ X u X0 xs M) v = (Gp D X0 xs).map (embS D (X.pl v)) := by
  unfold Hc
  rw [Xc_blkQ X u X0 xs M hup hd v, Gc_blkQ X u X0 xs M hW v, map_inv' X0 hup hd]
  have hc : ((X0⁻¹).map (embS D (X.pl v)))ᴴ = ((X0⁻¹)ᴴ).map (embS D (X.pl v)) :=
    (Matrix.conjTranspose_map _ fun t => emb_star X v t).symm
  rw [hc, ← Matrix.map_mul, ← Matrix.map_mul]
  rfl
end Formalism.L2.SG.Pf.NcReal.JX.NOf
