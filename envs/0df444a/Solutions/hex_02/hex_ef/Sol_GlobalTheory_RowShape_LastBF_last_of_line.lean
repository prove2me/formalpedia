-- Prove2me | solution 1 for GlobalTheory.RowShape.LastBF.last_of_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:37:50.673241+00:00
-- url     : https://prove2.me/submissions/4afe97d6-7a16-4581-ab4b-16178412d19f

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_62.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TiltSc
import Definitions.hex_b4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegLineLatticeAndBesselCoreLatticeSelfDualSplit
import Definitions.hex_10.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbeddingColumnLatticeIff
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanSingletonMulIdealCompletionIff
import Definitions.hex_53.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAdjYZeroMulVec
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselLastVectorMemHomLatticeIffIntegral
import Theorems.hex_81.hex_e6.Thm_GlobalTheory_RowShape_LastBF_mem_completedHomLattice_iff_selfDual_source
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ff.hex_8b.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_conj
import Theorems.hex_cc.hex_bf.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_conj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b0.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_int_conj
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a2.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_conj
import Theorems.hex_b6.hex_d4.Thm_Formalism_L2_Th1_F_ThetaZeroHermitianLemmas_herm_conj
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_1f.hex_a6.Thm_GlobalTheory_GoodPos_herm_conj
import Theorems.hex_ef.hex_c1.Thm_GlobalTheory_GoodPos_herm_smul
import Theorems.hex_cc.hex_83.Thm_GlobalTheory_GoodPos_incAdj_yZero_mulVec
import Theorems.hex_8f.hex_ba.Thm_GlobalTheory_GoodPos_int_conj
import Theorems.hex_4a.hex_d0.Thm_GlobalTheory_GoodPos_mxAt_adj
import Theorems.hex_7c.hex_52.Thm_GlobalTheory_GoodPos_mxAt_mul
import Theorems.hex_90.hex_15.Thm_GlobalTheory_GoodPos_mxAt_smul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_IwaPlace_LocSD_hermAt_mem_idAt
import Theorems.hex_b4.hex_58.Thm_GlobalTheory_IwaPlace_LocSD_isSDAt_latV
import Theorems.hex_29.hex_4c.Thm_GlobalTheory_SelfCube_herm_conj
import Theorems.hex_ef.hex_db.Thm_GlobalTheory_UnRep_ReflStep_herm_conj
import Theorems.hex_63.hex_ab.Thm_P2M_GlobalTheory_GoodPos_mxAt_mul__fca18b04fc4b
import Theorems.hex_a1.hex_d2.Thm_PI_PolynomialProperness_CoreW_herm_conj
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_18.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_herm_conj
import Theorems.hex_33.hex_6e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_RankOneLeviIdentities_int_conj
import Theorems.hex_25.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct nonZeroDivisors
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.RowShape GlobalTheory.RowShape.LastBF
open GlobalTheory.GoodPos GlobalTheory.FinPl.LatMem
variable {D : D7}
namespace GlobalTheory.RowShape.LastBF
theorem _root_.solution {V₀ W W₀ : HSp D} {ρ : ℕ} (d : HypDec W W₀ ρ) (z : Fin V₀.rank → D.host.E) {M : Lat V₀} (LW : Lat W)
    (hM : IsSelfDualC V₀ M) {x : Pl D} {m : (AE D)ˣ} (r : Fin ρ) (hr : r.1 + 1 = ρ)
    (hW : ∀ t ∈ idAt D (· = x), colMul d.jY r t ∈ latA W LW (· = x) ↔
      incA D D.host.xi0 * cA D (m : AE D) * t ∈ intAt D (· = x))
    (hz : ∀ a ∈ idAt D (· = x), a • ratV z ∈ latV V₀ M (· = x) ↔ ((m⁻¹ : (AE D)ˣ) : AE D) * a ∈ intAt D (· = x)) :
    ∀ a ∈ idAt D (· = x),
      d.incAdj V₀ (a • yZero V₀ ρ z) ∈ latO V₀ W (M : Set _) (LW : Set _) (· = x) ↔ a ∈ intAt D (· = x) := fun a ha => by
  have hsd := GlobalTheory.IwaPlace.LocSD.isSDAt_latV D V₀ M x hM
  have hmx : MxAt (· = x) (d.incAdj V₀ (a • yZero V₀ ρ z)) :=
    mxAt_mul _ (mxAt_smul _ (mxAt_mul' _ (mxAt_adj fun i j => Ideal.mul_mem_right _ _ ha)))
  rw [mem_completedHomLattice_iff_selfDual_source LW hM, and_iff_right hmx]
  have h1 := hz _ (Ideal.mul_mem_left _ (m : AE D) ha)
  rw [Units.inv_mul_cancel_left,
    hsd.2.2 (((m : AE D) * a) • ratV z) fun i => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ha)] at h1
  rw [← h1]
  refine forall₂_congr fun y hy => ?_
  rw [incAdj_yZero_mulVec d _ hr, hW _ (Ideal.mul_mem_left _ _ (GlobalTheory.IwaPlace.LocSD.hermAt_mem_idAt (hsd.1 y hy) _)),
    ← herm_conj V₀ y (((m : AE D) * a) • ratV z), int_conj, mul_smul]
  have e1 := herm_smul V₀ 1 m y (a • ratV z)
  rw [one_smul] at e1
  rw [e1]
  have e3 : incA D D.host.xi0 * incA D D.host.xi0⁻¹ = 1 := (xiU D).mul_inv
  refine iff_of_eq (congrArg (· ∈ _) ?_)
  linear_combination (cA D m * GlobalTheory.IwaPlace.hermAt V₀ y (a • ratV z)) * e3
end GlobalTheory.RowShape.LastBF
