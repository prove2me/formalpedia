-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.idx_M
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:11:58.053013+00:00
-- url     : https://prove2.me/submissions/d4fa3f77-ea34-464c-9f66-a4c950b06a6e

import Mathlib
import Definitions.hex_73.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRa
import Definitions.hex_34.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolIdxK
import Definitions.hex_6f.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_BaseLatticeLe
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_12.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FinrankSpanLb
import Definitions.hex_74.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRb
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_4a.hex_55.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_CovolumeSpans_Lb_le_aaLbS
import Theorems.hex_e0.hex_1e.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_CovolumeSpans_fg_aaLbS
import Theorems.hex_29.hex_93.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_IdxK_relIndex_eq
import Theorems.hex_46.hex_53.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_absNorm_mem_smul
import Theorems.hex_63.hex_06.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_free_sub
import Theorems.hex_3a.hex_17.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_hdepW
import Theorems.hex_cd.hex_5d.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_lattice_b_le_w
import Theorems.hex_91.hex_a7.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_smul_aaLbS
import Theorems.hex_bc.hex_e8.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_absNorm_ddS_ideal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (X : HidaSetting D)
open Formalism.L2.SG.Pf.NcReal.JX.CovB.IdxK
theorem solution (b : Fin D.R.rS) : (X.Lb.toAddSubgroup).relIndex (aaLbS X b).toAddSubgroup =
    (((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) := by
  obtain ⟨ι, hι, hιL, d, hd, hdL⟩ := free_sub X
  set I := Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI D ^ (D.R.rS - (b : ℕ)) with hI
  have hIb : I ≠ ⊥ := Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI_ne_bot _
  set a : 𝓞 D.host.E := ((Ideal.absNorm I : ℕ) : 𝓞 D.host.E)
  have ha : a ≠ 0 := by simp only [a]; exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.2 hIb)
  have haL : Ideal.span {a} • aaLbS X b ≤ X.Lb := (absNorm_mem_smul _ _).trans (smul_aaLbS X b).le
  have hdd : Ideal.span {d * a} • aaLbS X b ≤ LinearMap.range ι := by
    rw [← Ideal.span_singleton_mul_span_singleton, Submodule.mul_smul]
    exact (Submodule.smul_mono le_rfl haL).trans hdL
  have h := relIndex_eq (D.R.k + 1) I hIb (aaLbS X b) (fg_aaLbS X b) (hdepW X _ (lattice_b_le_w X b)) ι hι
    (hιL.trans (Lb_le_aaLbS X b)) (d * a) (mul_ne_zero hd ha) hdd
  rw [smul_aaLbS X b] at h
  rw [h, hI, map_pow, Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI, Formalism.L2.SG.Pf.NcReal.JX.CovB.absNorm_ddS_ideal]
