-- Prove2me | solution 1 for GlobalTheory.CuspRep.Central.continuous_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:14.536484+00:00
-- url     : https://prove2.me/submissions/7fc3ae5b-ce3e-4339-998c-12a6b4d97aa9

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Theorems.hex_48.hex_5c.Thm_GlobalTheory_CuspRep_Central_exists_open
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_f2.hex_74.Thm_GlobalTheory_CuspRep_RankOne_continuous_pInf
import Theorems.hex_2a.hex_e0.Thm_GlobalTheory_CuspRep_RankOne_exists_open
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.Central
theorem _root_.solution (π : CuspSub E a) (ω : Ideles E →* ℂˣ) (h : ∀ z, ∀ ψ ∈ π.V, rs a z ψ = ((ω z : ℂˣ) : ℂ) • ψ) :
    Continuous ω := by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  obtain ⟨g₀, hg₀⟩ : ∃ g, φ.1 g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (Subtype.ext (funext hc))
  have hinf : Continuous fun y => ω (infId E y) := by
    refine Units.isEmbedding_val₀.continuous_iff.2 ?_
    have e : (Units.val ∘ fun y => ω (infId E y)) =
        fun y => chart φ.1 g₀ (toL (GeneralLinearGroup.scalar (Fin a) y).val) / φ.1 g₀ := by
      funext y
      rw [chart_val, eq_div_iff hg₀, infGL, cornerGL_scalar]
      exact (congrFun (congrArg Subtype.val (h (infId E y) φ hφ)) g₀).symm
    rw [e]
    exact ((φ.2 g₀).continuousOn.comp_continuous
      (f := fun y : (Cinf E)ˣ => toL (GeneralLinearGroup.scalar (Fin a) y).val)
      (continuous_pi fun _ => Units.continuous_val).matrix_diagonal fun y => val_mem_invSet _).div_const _
  have hfin : Continuous fun k => ω (finId E k) := by
    obtain ⟨U, hU, hU'⟩ := exists_open π
    refine continuous_of_continuousAt_one (ω.comp (finId E)) (ContinuousAt.congr (f := fun _ => 1) continuousAt_const ?_)
    filter_upwards [hU.mem_nhds U.one_mem] with k hk
    refine Units.ext (smul_left_injective ℂ h0 ?_)
    exact (one_smul _ _).trans ((hU' k hk φ hφ).symm.trans (h _ φ hφ))
  have e : (ω : Ideles E → ℂˣ) = fun z => ω (infId E (Units.map (pInf E).toMonoidHom z)) *
      ω (finId E (Units.map (pFin E).toMonoidHom z)) := by
    funext g
    rw [← map_mul, infId_mul_finId]
  rw [e]
  exact (hinf.comp (Continuous.units_map _ RankOne.continuous_pInf)).mul
    (hfin.comp (Continuous.units_map _ continuous_snd))
end GlobalTheory.CuspRep.Central
