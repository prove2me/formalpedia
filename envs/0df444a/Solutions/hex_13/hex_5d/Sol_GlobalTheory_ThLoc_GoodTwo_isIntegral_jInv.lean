-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.isIntegral_jInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:18.28978+00:00
-- url     : https://prove2.me/submissions/8e03842f-0009-491c-b79e-8b4c3b037517

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_c3.hex_2a.Thm_GlobalTheory_isIntegral_modularJ_of_mul_mem
import Theorems.hex_1b.hex_d6.Thm_GlobalTheory_latticeCurve_j
import Theorems.hex_ea.hex_41.Thm_P2M_GlobalTheory_latticeCurve_c__6ffa6b5cc0c0
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO



set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution : Formalism.L2.Th1.CM.JInvariantIntegrality := by
  intro d L _ hd4 hcm
  obtain ⟨a, τ, ha, h⟩ := GlobalTheory.exists_lattice_eq_mul_tau L
  have e : Formalism.L2.Th1.CM.jInv L = (GlobalTheory.latticeCurve L).j := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', GlobalTheory.latticeCurve_Δ, GlobalTheory.latticeCurve_c₄,
      Formalism.L2.Th1.CM.jInv]
    ring
  rw [e, GlobalTheory.latticeCurve_j ha h]
  refine GlobalTheory.isIntegral_modularJ_of_mul_mem (α := Formalism.L2.Th1.CM.omegaK d) ?_ ?_
  · intro m hm
    have him := congrArg Complex.im hm
    simp [Formalism.L2.Th1.CM.omegaK] at him
    omega
  · intro x hx
    obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.1 hx
    obtain ⟨m', n', h'⟩ := (h _).1 (hcm _ ((h _).2 ⟨m, n, rfl⟩))
    refine Submodule.mem_span_pair.2 ⟨m', n', ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    apply mul_left_cancel₀ ha
    rw [h']; ring
end GlobalTheory.ThLoc.GoodTwo
