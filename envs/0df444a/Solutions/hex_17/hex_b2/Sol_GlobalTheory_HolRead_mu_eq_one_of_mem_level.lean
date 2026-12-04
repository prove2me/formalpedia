-- Prove2me | solution 1 for GlobalTheory.HolRead.mu_eq_one_of_mem_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:50:43.205051+00:00
-- url     : https://prove2.me/submissions/75a96af7-3028-449a-9664-dd4c3b1e535d

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_84.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDetRoot
import Definitions.hex_99.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameHeckeCharTrivialOnFiniteUnitsCongOne
import Definitions.hex_6e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterTrivialOnLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_16.hex_06.Thm_GlobalTheory_UnitDetRoot_exists_unit_detRoot
import Theorems.hex_e7.hex_6a.Thm_GlobalTheory_tame_heckeChar_eq_one_of_finUnit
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
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead
namespace GlobalTheory.HolRead
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : FamIn D.what₂.LL G Pl0 T0 D.R.m) (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F), LawsJ T → R.toLevCh.Is A.μ0 → ChiR T R → ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), GoodEmb T.Q.c (res T σ) → ∀ k ∈ T.Kf ((i : ℕ) + 1) (res T σ), T.mu ((i : ℕ) + 1) (res T σ) k = 1 := by
  intro D G _ _ Pl0 T0 A T _ R hT hL hC i σ hσ k hk
  have hj : InR D ((i : ℕ) + 1) := ⟨Nat.le_add_left _ _, i.2⟩
  have hodd : Odd (D.host.g 0 * D.host.g 1) :=
    ((D.host.g_prime 0).odd_of_ne_two (g_ne_two D 0)).mul ((D.host.g_prime 1).odd_of_ne_two (g_ne_two D 1))
  obtain ⟨hk1, hk2⟩ := (hT.levelK _ hj _ hσ k).1 hk
  obtain ⟨x, hxu, hxr, hxc⟩ := GlobalTheory.UnitDetRoot.exists_unit_detRoot D _ _ hodd k hk1 hk2
  have h0 : R.mu0 ((i : ℕ) + 1) x = 1 := by
    refine GlobalTheory.tame_heckeChar_eq_one_of_finUnit D _ _ (hL.mu0 i) (R.C.isMu0 i).tame _ (fun P hP => ?_) x hxu hxc
    refine (R.C.isMu0 i).unr P fun l hl => hP ?_
    have hl' : ((D.host.g l : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal := hl
    rw [Nat.cast_mul]
    fin_cases l
    · exact P.asIdeal.mul_mem_right _ hl'
    · exact P.asIdeal.mul_mem_left _ hl'
  obtain ⟨y, hy1, hy2⟩ := (hC i σ hσ).2.2.2.1 x hxu.1
  rw [h0, Circle.coe_one] at hy1
  have hy : algebraMap T.Q.c.F D.what₂.LL y = 1 :=
    D.what₂.embLL.injective (hy1.symm.trans (map_one _).symm)
  rw [hy, map_one] at hy2
  exact ((hT.muVal _ hj _ hσ).2 k x hxr).trans hy2
end GlobalTheory.HolRead
