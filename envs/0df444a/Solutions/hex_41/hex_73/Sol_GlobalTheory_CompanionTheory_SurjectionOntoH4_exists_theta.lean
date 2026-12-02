-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T17:25:40.326415+00:00
-- url     : https://prove2.me/submissions/31c8377d-cab0-4cde-9771-931fb0136f15

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_95.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemInjectiveExtensionStatement
import Definitions.hex_09.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemScalarTowerExtStatement
import Definitions.hex_ec.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PmExactnessOfExPStatement
import Definitions.hex_c6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExPOfCompatibleEquivStatement
import Definitions.hex_a6.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormsBasisStatement
import Definitions.hex_58.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeFormsMapInjectiveStatement
import Definitions.hex_f9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpanStatement
import Definitions.hex_60.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImageStatement
import Definitions.hex_2b.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartEmptyBaseChangeStatement
import Definitions.hex_b3.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartSingletonBaseChangeStatement
import Definitions.hex_1a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartExtendBaseChangeStatement
import Definitions.hex_1a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartBaseChangeMapUniqueStatement
import Definitions.hex_45.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChangeStatement
import Definitions.hex_52.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTheta
import Theorems.hex_e9.hex_bd.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_incl_poly
import Theorems.hex_5c.hex_9b.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_res_toR
import Theorems.hex_c0.hex_f4.Thm_GlobalTheory_T_chart_base_change_map_unique
import Theorems.hex_e5.hex_6a.Thm_GlobalTheory_T_chart_empty_base_change
import Theorems.hex_4f.hex_98.Thm_GlobalTheory_T_chart_extend_base_change
import Theorems.hex_b9.hex_89.Thm_GlobalTheory_T_chart_singleton_base_change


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {A : Type} [CommRing A] [Algebra K A] (C : ChartRings K A n d) :
    ∃ (θ : ∀ S, R0 K n d S →ₐ[K] C.R S) (hθ : ∀ S b, θ S (poly n K S b) = toR C S (phi C b)),
      (∀ {S T : Finset (Fin d)} (h : S ⊆ T) y, C.res h (θ S y) = θ T (incl (cone_mono h) y)) ∧
      ∀ S, IsBaseChange (Aa C) (thetaLin C (θ S) (hθ S)) := by
  have key : ∀ S, ∃ (θ : R0 K n d S →ₐ[K] C.R S) (hθ : ∀ b, θ (poly n K S b) = toR C S (phi C b)),
      IsBaseChange (Aa C) (thetaLin C θ hθ) := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · exact GlobalTheory.T.chart_empty_base_change C
    · obtain ⟨θ₁, h₁, hu, hb⟩ := GlobalTheory.T.chart_singleton_base_change C k
      exact GlobalTheory.T.chart_extend_base_change C S k hk θ₁ h₁ hu hb
  choose θ hθ bc using key
  refine ⟨θ, hθ, ?_, bc⟩
  intro S T h y
  have := GlobalTheory.T.chart_base_change_map_unique C ((C.res h).comp (θ S)) ((θ T).comp (incl (cone_mono h)))
    (fun b => by rw [AlgHom.comp_apply, hθ, res_toR]) (fun b => by rw [AlgHom.comp_apply, incl_poly h, hθ]) (θ T) (hθ T) (bc T)
  exact DFunLike.congr_fun this y
end GlobalTheory.CompanionTheory.SurjectionOntoH4
