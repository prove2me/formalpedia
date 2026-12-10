-- Prove2me | solution 1 for GlobalTheory.LocM.SharedLaws.nrm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T04:47:47.949006+00:00
-- url     : https://prove2.me/submissions/d46fb8e2-164f-4ee0-a48b-84a4e2f6dc36

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_b3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExistsStatement
import Definitions.hex_4a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyOfModToModIso
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompNonemptyFiniteGenFrTrdeg
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3a.hex_84.Thm_GlobalTheory_AbLaw_SecOn_exists_pow_smul_eq_zero
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_4f.hex_84.Thm_GlobalTheory_GenericFreeness_HasBasisAway_exists_pow_smul_eq_zero
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_a3.hex_d2.Thm_GlobalTheory_QCoh_exists_pow_smul_eq_zero
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open TopologicalSpace
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.SharedLaws
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.LocM.SharedLaws
theorem _root_.solution (hp : p ≠ 0) (Z : Mdl Y i₀) (F : Z.X.Modules) [F.IsQuasicoherent] (g₀ : Γ(F, ⊤)) (y : Z.Pt) :
    Mdl.nrm F ((F.presheaf.map (homOfLE (le_top : Z.genO ≤ ⊤)).op).hom g₀) y ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨U, hU, h, k, g, lam, hg, rfl⟩
  set g₁ : Γ(F, U) := (F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom g₀ with hg₁
  have e : U ⊓ Z.genO = Z.X.basicOpen ((p : ℕ) : Γ(Z.X, U)) := by
    rw [← map_natCast (Z.X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom, Scheme.basicOpen_res]
    rfl
  obtain ⟨n, hn⟩ := GlobalTheory.QCoh.exists_pow_smul_eq_zero F hU _ inf_le_left e (g - p ^ k • g₁) (by
    rw [map_sub, map_nsmul, sub_eq_zero]
    refine hg.trans (congrArg _ ?_)
    rw [hg₁]
    change (F.presheaf.map _ ≫ F.presheaf.map _).hom g₀ = (F.presheaf.map _ ≫ F.presheaf.map _).hom g₀
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl)
  have h2 := congrArg lam hn
  rw [map_smulₛₗ, map_zero, map_sub, map_nsmul, map_pow, map_natCast, smul_eq_mul] at h2
  have hp' : ((p : ↥(intO ↥y.C.S))) ≠ 0 := Nat.cast_ne_zero.2 hp
  have h3 : lam g = p ^ k • lam g₁ := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hp'))
  have h4 : ‖((lam g₁ : ↥(intO ↥y.C.S)) : ↥y.C.S)‖ ≤ 1 := (lam g₁).2
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [h3, nsmul_eq_mul]
  push_cast
  rw [norm_mul, norm_pow, y.C.norm_p, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hp0, one_pow, one_mul]
  exact h4
end GlobalTheory.LocM.SharedLaws
