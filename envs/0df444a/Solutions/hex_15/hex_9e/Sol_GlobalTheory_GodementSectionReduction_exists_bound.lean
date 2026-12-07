-- Prove2me | solution 1 for GlobalTheory.GodementSectionReduction.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:46:39.291852+00:00
-- url     : https://prove2.me/submissions/235706f8-d088-4f17-a118-6c7218e4d7ef

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_e2.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetGramSmul
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerInductionLaw
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SummableOfCount
import Definitions.hex_4e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GodementSectionInvariantConvergent
import Theorems.hex_e9.hex_9d.Thm_GlobalTheory_GodementSectionReduction_pY_mul
import Theorems.hex_3e.hex_09.Thm_GlobalTheory_GodementSectionReduction_pY_row
import Theorems.hex_2b.hex_b2.Thm_GlobalTheory_GodementSectionReduction_bound_aux
import Theorems.hex_a6.hex_fa.Thm_Formalism_FrobeniusOrbits_ThickOrbit_bound_aux
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_08.hex_49.Thm_GlobalTheory_Eis_Conv_Bdd_entries
import Theorems.hex_a5.hex_32.Thm_GlobalTheory_GodementSectionReduction_adj_dg
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_ba.Thm_GlobalTheory_MixModel_continuous_mt
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_MixModel_mem_ratMx
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_c4.hex_f7.Thm_GlobalTheory_T_compact_adeles_rational_points_finite_eventually_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal TensorProduct
open NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis GlobalTheory.Eis.Conv GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GodementSectionReduction
open Formalism.UG (bc)
variable {D : D7} {T T₀ : HSp D} {r : ℕ}
variable (d : HypDec T T₀ r)
namespace GlobalTheory.GodementSectionReduction
theorem _root_.solution {W : Set (GA D T)} (hW : IsCompact W) : ∃ m₀ : ℕ, ∀ b c (l : Fin r → ℤ), ∀ w ∈ W,
    d.nB b * d.nC c * d.levi (dg (hf D) l) * w ∈ GQ T → ∀ i, -(m₀ : ℤ) ≤ l i := by
  have hc : Continuous fun w : GA D T => d.pY ⬝ mt T w := continuous_const.matrix_mul (continuous_mt T)
  have hb : Bdd fun w : W => (w : GA D T) := ⟨W, hW, fun w => w.2⟩
  obtain ⟨Ω, hΩ, h⟩ := (hb.map hc).entries
  obtain ⟨m₀, hm₀⟩ := (GlobalTheory.T.compact_adeles_rational_points_finite_eventually_zero _ _ Ω hΩ).2
  refine ⟨m₀, fun b c l w hw hg i => ?_⟩
  have h1 := pY_mul d b c (dg (hf D) l) w
  have h2 := pY_row d (d.nB b * d.nC c * d.levi (dg (hf D) l) * w) i
  rw [adj_dg] at h1
  generalize d.nB b * d.nC c * d.levi (dg (hf D) l) * w = g at hg h1 h2
  obtain ⟨y, hy⟩ := mem_ratMx.1 (ratMx_mul (rat_mem d.qY) ((mem_GQ_iff T g).1 hg))
  replace hy : rat y = d.pY ⬝ mt T g := hy
  rw [← hy] at h1 h2
  exact bound_aux (incA D) hm₀ (h ⟨w, hw⟩) h1 i h2
end GlobalTheory.GodementSectionReduction
