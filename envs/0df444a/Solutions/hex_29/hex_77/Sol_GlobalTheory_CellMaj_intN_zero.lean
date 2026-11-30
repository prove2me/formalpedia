-- Prove2me | solution 1 for GlobalTheory.CellMaj.intN_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:17:19.574441+00:00
-- url     : https://prove2.me/submissions/da8e0957-21cc-486a-8e58-d2bd58b1d2d4

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellDataSupport
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellConv
import Theorems.hex_d5.hex_6d.Thm_Formalism_FourierDecayAlt_P_B2x9_ae_mem
import Theorems.hex_b0.hex_fb.Thm_Formalism_FourierDecayAlt_P_B7_ae_mem
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_7e.hex_7d.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_ae_mem
import Theorems.hex_f0.hex_4f.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_ae_mem
import Theorems.hex_57.hex_64.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_gN_meas
import Theorems.hex_9d.hex_d4.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_ae_mem
import Theorems.hex_6b.hex_f1.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_gN_meas
import Theorems.hex_ce.hex_c4.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_ae_mem
import Theorems.hex_42.hex_aa.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_sz_N_zero
import Theorems.hex_dc.hex_bd.Thm_PI_PolynomialProperness_GN_gN_ge_one
import Theorems.hex_46.hex_ff.Thm_QnRdSkewW_ae_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellMaj
open Formalism.FourierDecayAlt
namespace GlobalTheory.CellMaj
theorem _root_.solution {k : ℕ} {μN : Measure (Mt k 0)} (hN : B.IsHaarOn (Nset k 0) μN) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x : Mt k 0 => B.gN (Matrix.of x) ^ (-a)) μN := by
  have hsub : (Nset k 0 : Set (B.Mat k 0)) ⊆ {(1 : B.Mat k 0)} := fun x hx => P.SliceLastLevel.sz_N_zero hx
  have hfin : IsFiniteMeasure μN := by
    refine ⟨?_⟩
    calc μN Set.univ ≤ μN (Nset k 0) + μN (Nset k 0)ᶜ := measure_univ_le_add_compl _
      _ = μN (Nset k 0) := by rw [hN.conc, add_zero]
      _ ≤ μN {(1 : B.Mat k 0)} := measure_mono hsub
      _ < ∞ := hN.finite_compact _ isCompact_singleton
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (((P.HaarUniquenessConjugation.gN_meas k 0).pow_const _).aestronglyMeasurable) ?_
  filter_upwards [P.Dx2.OrbJ.ae_mem hN] with x hx
  have h1 : 1 ≤ B.gN (Matrix.of x : B.Mat k 0) := P.BetaSesquilinearity.gN_ge_one hx.1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
end GlobalTheory.CellMaj
