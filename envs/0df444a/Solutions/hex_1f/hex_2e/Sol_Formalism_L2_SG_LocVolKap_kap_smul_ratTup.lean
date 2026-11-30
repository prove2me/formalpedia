-- Prove2me | solution 1 for Formalism.L2.SG.LocVolKap.kap_smul_ratTup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:38:01.800007+00:00
-- url     : https://prove2.me/submissions/c42ea8fa-e696-4cf4-bd6c-8ac0831a71e5

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
import Theorems.hex_6c.hex_67.Thm_Formalism_L2_SG_LocVolKap_rhoV_incl
import Theorems.hex_29.hex_7a.Thm_Formalism_L2_SG_LocVolKap_map_mulVec_rhoV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable (I : Formalism.MainNotions.S.AutInst) (v : HeightOneSpectrum (𝓞 I.F))
namespace Formalism.L2.SG.LocVolKap
theorem _root_.solution {a : ℕ} (x : I.Gf) (Y : Fin a → Fin I.n → I.E) (b : Fin a) :
    ((kap I v x) • ratTup (F := I.F) (Fv I.F v) Y) b = rhoV I v (I.fmat x *ᵥ incl I (Y b)) := by
  rw [← map_mulVec_rhoV, rhoV_incl]
  rfl
end Formalism.L2.SG.LocVolKap
