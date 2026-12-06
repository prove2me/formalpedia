-- Prove2me | solution 2 for GlobalTheory.LoopC.RowGlue.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:28:47.810503+00:00
-- url     : https://prove2.me/submissions/f2a40634-8e63-498d-ba9b-11dfa8841575

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_f3.hex_43.Thm_GlobalTheory_LoopC_RowGlue_hypFrame
import Theorems.hex_f9.hex_43.Thm_GlobalTheory_LoopC_RowGlue_IsHypFrame_isLattice
import Theorems.hex_42.hex_6a.Thm_GlobalTheory_LoopC_RowGlue_ddS_ne_zero
import Theorems.hex_3d.hex_b0.Thm_GlobalTheory_LoopC_RowGlue_mem_Wb
import Theorems.hex_77.hex_30.Thm_GlobalTheory_LoopC_RowGlue_glue_eq
import Theorems.hex_01.hex_31.Thm_GlobalTheory_LoopC_RowGlue_glue_unimodular_iff
import Theorems.hex_87.hex_62.Thm_GlobalTheory_LoopC_RowGlue_glue_inf_Wb
import Theorems.hex_ed.hex_16.Thm_GlobalTheory_LoopC_RowGlue_glue_Lsub
import Theorems.hex_a1.hex_70.Thm_GlobalTheory_LoopC_RowGlue_glue_XLam
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_LoopC_RowGlue_mem_of_mem_sup_X
import Theorems.hex_41.hex_de.Thm_GlobalTheory_LoopC_RowGlue_zmOf_mem_Wb
import Theorems.hex_c9.hex_ef.Thm_GlobalTheory_LoopC_RowGlue_iXY_mem_Wb
import Theorems.hex_7d.hex_32.Thm_GlobalTheory_LoopC_RowGlue_mem_genus_of_unimodular
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3d.hex_9e.Thm_Formalism_MainNotions_hT_swap_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f3.hex_75.Thm_GlobalTheory_IsAdicFamily_of_le
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e7.hex_35.Thm_GlobalTheory_Mass_RowPerp_exists_smul_mem
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c8.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_exists_smul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {L : LatV D}
open Matrix
open scoped ENNReal
namespace GlobalTheory.LoopC.RowGlue
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), 1 ≤ Tu D u → IsBase D u F0 → IsRowLat D F0 Λ → (IsSplit D F0 Λ → Λ ⊓ toO (hS D) (Wb D) ∈ glueSet D u (L0X D Λ (lf D F0)) ∧ Lsub Λ (lf D F0) = (Λ ⊓ toO (hS D) (Wb D)) ⊔ toO (hS D) F0.X) ∧ (∀ L' : LatW D, ∀ L ∈ glueSet D u L', IsRowLat D F0 (XS D F0 ⊔ L ⊔ YS D) ∧ IsSplit D F0 (XS D F0 ⊔ L ⊔ YS D) ∧ (XS D F0 ⊔ L ⊔ YS D) ⊓ toO (hS D) (Wb D) = L) := by
  rintro D u F0 Λ - ⟨he, hz⟩ ⟨-, ⟨hlat, huni, hlift, hconv, hprim⟩, hX⟩
  refine ⟨fun hsp => ?_, ?_⟩
  · have hL : ∀ w ∈ Λ ⊓ toO (hS D) (Wb D), w ∈ Wb D := fun w hw => hw.2
    have hsub : Lsub Λ (lf D F0) = (Λ ⊓ toO (hS D) (Wb D)) ⊔ toO (hS D) F0.X := by
      rw [← glue_Lsub he hL, ← show Λ = _ from hsp]
    have hspan : spanE (hS D) (Λ ⊓ toO (hS D) (Wb D)) = Wb D := by
      refine le_antisymm (Submodule.span_le.2 hL) fun w hw => ?_
      obtain ⟨d, hd0, hd⟩ := GlobalTheory.Mass.RowPerp.exists_smul_mem hlat w
      have h1 : d • w ∈ Λ ⊓ toO (hS D) (Wb D) := ⟨hd, (toO (hS D) (Wb D)).smul_mem d hw⟩
      have h2 := Submodule.smul_mem _ (algebraMap (𝓞 D.host.E) D.host.E d)⁻¹ (Submodule.subset_span (R := D.host.E) h1)
      rwa [← algebraMap_smul D.host.E d w,
        inv_smul_smul₀ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 D.host.E) D.host.E)).mpr hd0)] at h2
    refine ⟨⟨hlat.fg.of_le inf_le_left, hspan, ?_, ⟨hz ▸ hlift.1, zmOf_mem_Wb u⟩, fun c hc => hprim c ?_, ?_⟩, hsub⟩
    · refine Eq.trans ?_ ((glue_unimodular_iff he hL).1 (by rwa [← show Λ = _ from hsp]))
      exact congrArg (fun U => dual (hS D).hT (Λ ⊓ toO (hS D) (Wb D)) ⊓ toO (hS D) U) hspan
    · rw [hsub]
      exact Submodule.mem_sup_left (hz ▸ hc)
    · ext w
      refine ⟨fun a => ⟨hsub.ge (Submodule.mem_sup_left a), ?_⟩, fun a => ?_⟩
      · change (hS D).hT F0.z (D.sp.iXY 0 w) = 0
        rw [hz]
        refine Formalism.MainNotions.hT_swap_zero ?_
        rw [D7.zmOf, map_smul, D.sp.zm_orth, smul_zero]
      · exact mem_of_mem_sup_X he hL (iXY_mem_Wb w) (hsub.le a.1)
  · rintro L' L ⟨hfg, hspan, hdual, hzL, hpr, -⟩
    have hL : ∀ w ∈ L, w ∈ Wb D := fun w hw => hspan.le (Submodule.subset_span hw)
    have h1 : Submodule.IsLattice D.host.E (XS D F0 ⊔ L ⊔ YS D) := by
      rw [glue_eq he]
      exact (hypFrame D).isLattice (fun a => zpow_ne_zero _ (ddS_ne_zero D)) (fun a => zpow_ne_zero _ (ddS_ne_zero D))
        hfg fun w hw => hspan.ge ((mem_Wb D w).2 hw)
    have h2 : IsUnimodular (hS D).hT (XS D F0 ⊔ L ⊔ YS D) := by
      refine (glue_unimodular_iff he hL).2 (Eq.trans ?_ hdual)
      exact congrArg (fun U => dual (hS D).hT L ⊓ toO (hS D) U) hspan.symm
    have h3 := glue_inf_Wb he hL
    refine ⟨⟨mem_genus_of_unimodular h1 h2, ⟨h1, h2, ⟨?_, rfl⟩, ?_, fun c hc => hpr c ?_⟩, glue_XLam he hL⟩, ?_, h3⟩
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hz ▸ hzL))
    · rw [glue_XLam he hL, ← hX]
      exact hconv
    · rw [glue_Lsub he hL] at hc
      exact mem_of_mem_sup_X he hL ((Wb D).smul_mem c (zmOf_mem_Wb u)) (hz ▸ hc)
    · rw [IsSplit, h3]
end GlobalTheory.LoopC.RowGlue
