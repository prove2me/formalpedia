-- Prove2me | solution 1 for GlobalTheory.CuspRep.RankOne.continuous_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:24:30.980733+00:00
-- url     : https://prove2.me/submissions/567fc83c-c2c2-45ac-811d-5bdb613dfd7d

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Theorems.hex_2a.hex_e0.Thm_GlobalTheory_CuspRep_RankOne_exists_open
import Theorems.hex_f2.hex_74.Thm_GlobalTheory_CuspRep_RankOne_continuous_pInf
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.RankOne
theorem _root_.solution (π : CuspSub E 1) (ω : GA E 1 →* ℂˣ) (h : ∀ g, ∀ ψ ∈ π.V, rt E 1 g ψ = ((ω g : ℂˣ) : ℂ) • ψ) :
    Continuous ω := by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  obtain ⟨g₀, hg₀⟩ : ∃ g, φ.1 g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (Subtype.ext (funext hc))
  have hinf : Continuous fun y => ω (infGL E 1 y) := by
    refine Units.isEmbedding_val₀.continuous_iff.2 ?_
    have e : (Units.val ∘ fun y => ω (infGL E 1 y)) = fun y => chart φ.1 g₀ (toL y.val) / φ.1 g₀ := by
      funext y
      rw [chart_val, eq_div_iff hg₀]
      exact (congrFun (congrArg Subtype.val (h (infGL E 1 y) φ hφ)) g₀).symm
    rw [e]
    exact ((φ.2 g₀).continuousOn.comp_continuous (f := fun y : GL (Fin 1) (Cinf E) => toL y.val)
      (Units.continuous_val (M := Matrix (Fin 1) (Fin 1) (Cinf E))) val_mem_invSet).div_const _
  have hfin : Continuous fun k => ω (finGL E 1 k) := by
    obtain ⟨U, hU, hU'⟩ := exists_open π
    refine continuous_of_continuousAt_one (ω.comp (finGL E 1)) (ContinuousAt.congr (f := fun _ => 1) continuousAt_const ?_)
    filter_upwards [hU.mem_nhds U.one_mem] with k hk
    refine Units.ext (smul_left_injective ℂ h0 ?_)
    exact (one_smul _ _).trans ((hU' k hk φ hφ).symm.trans (h _ φ hφ))
  have e : (ω : GA E 1 → ℂˣ) = fun g => ω (infGL E 1 (GeneralLinearGroup.map (pInf E) g)) *
      ω (finGL E 1 (GeneralLinearGroup.map (pFin E) g)) := by
    funext g
    rw [← map_mul, infGL_mul_finGL]
  rw [e]
  exact (hinf.comp (Continuous.units_map _ (continuous_id.matrix_map continuous_pInf))).mul
    (hfin.comp (Continuous.units_map _ (continuous_id.matrix_map continuous_snd)))
end GlobalTheory.CuspRep.RankOne
