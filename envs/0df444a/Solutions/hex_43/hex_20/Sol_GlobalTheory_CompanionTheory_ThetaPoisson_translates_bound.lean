-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaPoisson.translates_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T00:02:43.305715+00:00
-- url     : https://prove2.me/submissions/cf8b5fb0-d1df-42fc-951c-57fc9778d241

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_15.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondOnCommonRangeOfSecond
import Definitions.hex_d7.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralEqTsumFd
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantWeylInvolution
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_91.hex_52.Thm_GlobalTheory_BesselChar_StrictUp_mul_left
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_3a.hex_44.Thm_GlobalTheory_SchwartzPure_isSchwartzBruhat_of_mem_schwartzA
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5d.hex_f3.Thm_GlobalTheory_SiegelWeilLitCompare_summable_iff
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a8.hex_22.Thm_GlobalTheory_T_exists_summable_bound_schwartz_majorant_rational_translates
import Theorems.hex_da.hex_e6.Thm_GlobalTheory_T_schwartzBruhatAdelicMatrix_continuous_le_majorant
import Theorems.hex_93.hex_2e.Thm_GlobalTheory_Unf_maj_nonneg
import Theorems.hex_4a.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_nonneg
import Theorems.hex_65.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_maj_nonneg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaPoisson
variable {D : D7} {m n : ℕ}
namespace GlobalTheory.CompanionTheory.ThetaPoisson
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (φ : schwartzA θ m n) (Q : Set (Mx D m n)) (hQ : IsCompact Q) :
    ∃ b : ratMx D m n → ℝ, Summable b ∧ ∀ x ∈ Q, ∀ ξ : ratMx D m n, ‖φ.1 (ξ + x)‖ ≤ b ξ := by
  obtain ⟨N, hN⟩ := GlobalTheory.T.exists_summable_bound_schwartz_majorant_rational_translates D θ hθ m n
  obtain ⟨-, K, hK, hC⟩ := GlobalTheory.T.schwartzBruhatAdelicMatrix_continuous_le_majorant D θ hθ m n φ.1
    (GlobalTheory.SchwartzPure.isSchwartzBruhat_of_mem_schwartzA D θ hθ m n φ.1 φ.2)
  obtain ⟨C, hC⟩ := hC N
  obtain ⟨b, hb, hb'⟩ := hN K Q hK hQ
  refine ⟨fun γ => |C| * b ((ratEquiv D m n).symm γ), ((ratEquiv D m n).symm.summable_iff.2 hb).mul_left |C|, ?_⟩
  intro x hx γ
  obtain ⟨ξ, rfl⟩ := (ratEquiv D m n).surjective γ
  have h1 := hb' x hx ξ
  have h2 := hC (x + rat ξ)
  have e : ((ratEquiv D m n ξ : Mx D m n) + x) = x + rat ξ := add_comm _ _
  rw [e]
  beta_reduce
  rw [Equiv.symm_apply_apply]
  exact h2.trans (mul_le_mul (le_abs_self C) h1 (GlobalTheory.Unf.maj_nonneg _ _ _ _) (abs_nonneg C))
end GlobalTheory.CompanionTheory.ThetaPoisson
