-- Prove2me | solution 1 for GlobalTheory.AdSpan.TorWt.fvec_Th_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:56.773515+00:00
-- url     : https://prove2.me/submissions/6d2292a3-cea3-4ebd-8a85-cbfeae510f28

import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_2a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestFunctionOfFockVacuumThetaFunctionStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_97.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorTestThetaZeroEqThetaSeriesStatement
import Definitions.hex_a7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorLawsStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeakWeilRepCarriesDerivativesVacuaFockVectorsStatement
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinearStatement
import Definitions.hex_55.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUniqueStatement
import Definitions.hex_6a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivarStatement
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPeriodMapHomeomorphRiemannFormDensityStatement
import Definitions.hex_d1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeightStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_23.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactTorusActsFockVectorRowHighest
import Theorems.hex_d0.hex_5f.Thm_GlobalTheory_AdSpan_TorWt_eq_zero_of_rho_finW_zero
import Theorems.hex_71.hex_d4.Thm_GlobalTheory_AdSpan_TorWt_rho_add_smul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_0e.hex_df.Thm_GlobalTheory_T_adelicZakTheta_exists_unique
import Theorems.hex_73.hex_10.Thm_GlobalTheory_T_fockPolynomialVector_laws
import Theorems.hex_c3.hex_b6.Thm_GlobalTheory_T_fockPolynomialVector_testTheta_zero_eq_thetaSeries
import Theorems.hex_03.hex_d2.Thm_GlobalTheory_T_symplecticCharacter_real_finite_points_match
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_T_thetaFunction_space_heisenberg_laws
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_T_thetaKernel_orthonormalFrame_inDomain_periodLinear
import Theorems.hex_20.hex_53.Thm_GlobalTheory_T_thetaKernel_testFunction_map_linear_injective_equivariant
import Theorems.hex_04.hex_33.Thm_GlobalTheory_T_thetaSeries_testFunction_holomorphic_weight
import Theorems.hex_5a.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimA_sympl
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdSpan GlobalTheory.AdSpan.TorWt
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.AdSpan.TorWt
theorem _root_.solution (C : Ctx S T) {B B' : C.Bas} (hB : C.IsB B) (hB' : C.IsB B') {b : Frame C.X.Ψ T.rank}
    (hb : b ∈ Bor C.X.Ψ T.rank) (hx : C.xB B' = rmul (C.xB B) b)
    (c : C.X.Ψ → Fin C.q0 → ℕ) (c' : C.X.Ψ → Fin C.X.p0 → ℕ) (Q : MvPolynomial (FVar D T.rank S.rank) ℂ)
    (hQ : C.toH Q ∈ Harm.rowHighest ℂ c c') (φ : TF S.rank C.g) (hφ : SW.IsSB φ) :
    C.fvec B' (C.Th (C.xB B') φ) Q = bchar (wtOf C.X C.hr c c' S.rank) b • C.fvec B (C.Th (C.xB B) φ) Q := by
  obtain ⟨h0th, hlin, hfl⟩ := GlobalTheory.T.thetaFunction_space_heisenberg_laws D S T C
  have hdom := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B hB).2.1
  have hdom' := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B' hB').2.1
  have hth : ∀ x ∈ C.X.dom, ∀ ψ : TF S.rank C.g, SW.IsSB ψ → C.IsTh (C.Th x ψ) :=
    fun x hx ψ hψ => (GlobalTheory.T.adelicZakTheta_exists_unique D S T C x hx ψ hψ).1.1
  have hhe : ∀ (y : Matrix (Fin S.rank) (Fin T.rank) D.host.E) (ψ : TF S.rank C.g), SW.IsSB ψ →
      SW.IsSB (heisG C.X C.bas y ψ) := fun y ψ h =>
    ((GlobalTheory.SW.heisG_laws D.host.E T.rank C.X C.g C.bas C.idx S.rank C.sympl C.even).2.2.2 y ψ h).1
  have hw := (GlobalTheory.T.thetaSeries_testFunction_holomorphic_weight D.host.E T.rank C.X C.g C.q0 C.hr C.bas C.idx S.rank C.sympl C.even c c')
  set la := bchar (wtOf C.X C.hr c c' S.rank) b
  have t1 : C.IsTh (C.fvec B' (C.Th (C.xB B') φ) Q) :=
    (GlobalTheory.T.fockPolynomialVector_laws D S T C B' hB' (fun _ => 1) _ (hth _ hdom' φ hφ) Q).1
  have t2 : C.IsTh (C.fvec B (C.Th (C.xB B) φ) Q) :=
    (GlobalTheory.T.fockPolynomialVector_laws D S T C B hB (fun _ => 1) _ (hth _ hdom φ hφ) Q).1
  have tG : C.IsTh (C.fvec B' (C.Th (C.xB B') φ) Q + (-la) • C.fvec B (C.Th (C.xB B) φ) Q) :=
    ((hlin _ _ t1 ((hfl _ t2).1 (-la))).1)

  have val : ∀ (B₀ : C.Bas), C.IsB B₀ → C.xB B₀ ∈ C.X.dom → ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E,
      C.rho (finW S T y) (C.fvec B₀ (C.Th (C.xB B₀) φ) Q) 0 =
        thP C.X C.hr C.bas C.idx (heisG C.X C.bas (-y) φ) (C.toH Q) (C.xB B₀) := by
    intro B₀ hB₀ hd₀ y
    have e1 := (GlobalTheory.T.fockPolynomialVector_laws D S T C B₀ hB₀ (fun _ => 1) _ (hth _ hd₀ φ hφ) Q).2.2.2.2.2 (finW S T y)
      ((GlobalTheory.T.symplecticCharacter_real_finite_points_match D S T C).2.2.2.2.2.2.2 y).2.1
    rw [← e1, ((GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C _ hd₀ φ hφ).2.2.1 y)]
    exact ((GlobalTheory.T.fockPolynomialVector_testTheta_zero_eq_thetaSeries D S T C).2 B₀ hB₀ _ (hhe (-y) φ hφ)).2 Q
  have hG := eq_zero_of_rho_finW_zero C tG fun y => by
    rw [rho_add_smul, Pi.add_apply, Pi.smul_apply, val B' hB' hdom' y, val B hB hdom y, hx,
      (hw _ (hhe (-y) φ hφ) _ hQ).2.1 _ hdom b hb, smul_eq_mul]
    ring
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hG
  exact hG
end GlobalTheory.AdSpan.TorWt
