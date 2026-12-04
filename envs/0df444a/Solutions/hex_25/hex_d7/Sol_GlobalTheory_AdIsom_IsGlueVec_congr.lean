-- Prove2me | solution 1 for GlobalTheory.AdIsom.IsGlueVec.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:19:32.166965+00:00
-- url     : https://prove2.me/submissions/9d5916b1-c214-4d29-bfbd-017d5ce4578d

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_e8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatGlueLatIffDual
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_AdIsom_inc_Tu_mem
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8d.hex_6a.Thm_GlobalTheory_AdIsom_add_mem_hat
import Theorems.hex_9f.hex_58.Thm_GlobalTheory_AdIsom_cjA_hA
import Theorems.hex_27.hex_66.Thm_GlobalTheory_AdIsom_cjA_mem
import Theorems.hex_c9.hex_65.Thm_GlobalTheory_AdIsom_hA_sub_left
import Theorems.hex_ec.hex_84.Thm_GlobalTheory_AdIsom_hA_sub_right
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_AdIsom_smul_mem_hat
import Theorems.hex_e4.hex_ee.Thm_GlobalTheory_AdIsom_sub_mem_hat
import Theorems.hex_82.hex_0f.Thm_GlobalTheory_Member_PrincLevel_smul_mem_hat
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_PrincInLevel_smul_mem_hat
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
variable {Y X : HSp D} {ι : X.V →ₗ[D.host.E] Y.V} {z : Y.V} {u : D.what₂.Word}
namespace GlobalTheory.AdIsom
namespace IsGlueVec
theorem _root_.solution {L₀ : Lat X} {f f' : Fin X.rank → EAf D} (h : IsGlueVec X u L₀ f) (hf : f - f' ∈ hat L₀) :
    IsGlueVec X u L₀ f' := by
  obtain ⟨d, rfl⟩ : ∃ d, f' = f - d := ⟨f - f', (sub_sub_cancel _ _).symm⟩
  rw [sub_sub_cancel] at hf
  refine ⟨?_, h.int, fun y hy => ?_, ?_, fun y hy => ?_⟩
  · rw [smul_sub]; exact sub_mem_hat h.mul_mem (smul_mem_hat (inc_Tu_mem u) hf)
  · rw [hA_sub_left]; exact sub_mem (h.pair y hy) (h.int d hf y hy)
  · have h1 : hA X d f ∈ OA D := by rw [← cjA_hA]; exact cjA_mem (h.pair d hf)
    have := sub_mem (sub_mem h.norm (h.pair d hf)) (sub_mem h1 (h.int d hf d hf))
    rw [hA_sub_left, hA_sub_right, hA_sub_right]
    convert this using 1
    ring
  · obtain ⟨a, ha, H⟩ := h.dual y hy
    refine ⟨a, ha, ?_⟩
    convert add_mem_hat H (smul_mem_hat ha hf) using 1
    rw [smul_sub]; abel
end IsGlueVec
end GlobalTheory.AdIsom
