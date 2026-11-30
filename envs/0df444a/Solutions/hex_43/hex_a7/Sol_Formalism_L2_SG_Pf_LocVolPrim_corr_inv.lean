-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocVolPrim.corr_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:43.408204+00:00
-- url     : https://prove2.me/submissions/75cf99f0-094d-4a98-85f9-10b93f2ec401

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_3d.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocFramePrimJoint
import Definitions.hex_3b.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolPrim
import Theorems.hex_6f.hex_ec.Thm_Formalism_L2_SG_Pf_LocVolPrim_corr_one
import Theorems.hex_a6.hex_b6.Thm_Formalism_L2_SG_Pf_LocVolPrim_corr_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocVolPrim
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
  Formalism.L2.SG.HidaSetting
open scoped nonZeroDivisors
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable (ι : K ≃+* L)
namespace Formalism.L2.SG.Pf.LocVolPrim
theorem _root_.solution {A B} (h : CorrFI ι A B) (hA : A ≠ 0) (hB : B ≠ 0) : CorrFI ι A⁻¹ B⁻¹ := by
  intro y
  rw [FractionalIdeal.mem_inv_iff hA, FractionalIdeal.mem_inv_iff hB]
  constructor
  · intro H b hb
    have h1 := (corr_one ι (y * ι.symm b)).1 (H (ι.symm b) ((corr_symm ι h b).2 hb))
    rwa [map_mul, RingEquiv.apply_symm_apply] at h1
  · intro H a ha
    have h1 := H (ι a) ((h a).1 ha)
    rw [← map_mul] at h1
    exact (corr_one ι _).2 h1
end Formalism.L2.SG.Pf.LocVolPrim
