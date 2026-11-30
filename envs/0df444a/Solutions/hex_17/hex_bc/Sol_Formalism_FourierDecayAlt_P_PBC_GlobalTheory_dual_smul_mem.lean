-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.GlobalTheory.dual_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:51:35.141068+00:00
-- url     : https://prove2.me/submissions/402bd27b-1839-4160-aa3a-4072f749a281

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_b3.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstNormRealNonneg
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_e2.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsdFormConjRewrite
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Definitions.hex_30.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCBlk
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC Formalism.FourierDecayAlt.P.PBC.GlobalTheory
open Formalism.FourierDecayAlt Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBC.GlobalTheory
theorem _root_.solution {f : ℕ} (La : Submodule ℤ (crystallineComparison.V f)) [DiscreteTopology La] [IsZLattice ℝ La] (g : ℝ)
    (hg : g ≠ 0) : ∃ (Lm : Submodule ℤ (crystallineComparison.V f)) (_ : DiscreteTopology Lm) (_ : IsZLattice ℝ Lm),
      ∀ σ ∈ crystallineComparison.dualSet La, g • σ ∈ Lm := by
  let b0 : Module.Basis (Fin (Module.finrank ℤ La)) ℝ (crystallineComparison.V f) :=
    (Pi.basisFun ℝ (Fin (Module.finrank ℤ La))).map (Formalism.FourierDecayAlt.P.PairingConjugationLemmas.Le La).symm
  let bd := b0.isUnitSMul (w := fun _ => g) (fun _ => isUnit_iff_ne_zero.mpr hg)
  refine ⟨Submodule.span ℤ (Set.range bd), inferInstance, inferInstance, ?_⟩
  intro σ hσ
  obtain ⟨m, rfl⟩ := Formalism.FourierDecayAlt.P.PairingConjugationLemmas.ψd_surj La σ hσ
  have hx : (fun j => ((m j : ℤ) : ℝ)) = ∑ j, ((m j : ℤ) : ℝ) • Pi.basisFun ℝ (Fin (Module.finrank ℤ La)) j :=
    ((Pi.basisFun ℝ _).sum_repr _).symm
  have h : g • Formalism.FourierDecayAlt.P.PairingConjugationLemmas.ψd La m = ∑ j, (m j) • bd j := by
    unfold Formalism.FourierDecayAlt.P.PairingConjugationLemmas.ψd
    rw [hx, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Module.Basis.isUnitSMul_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_comm]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
end Formalism.FourierDecayAlt.P.PBC.GlobalTheory
