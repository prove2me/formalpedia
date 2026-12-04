-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.FdegHpk.fdegOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:57:55.311458+00:00
-- url     : https://prove2.me/submissions/d251882b-284f-4717-9550-7110ea31dec4

import Mathlib
import Definitions.hex_3c.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeBoundOfHolomorphicContinuation
import Definitions.hex_f5.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselSquareIntegrable_SchurHpk
import Definitions.hex_61.hex_05.Def_Formalism_PeriodIntegrals_HCFdeg
import Definitions.hex_55.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeScaling_FdegScaleOf
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FdegHpk
open PI.UpqRep
variable {n : ℕ}
namespace PI.UnitaryGroupMassFormula.FdegHpk
theorem _root_.solution {ε : Fin n → Bool} (μ : Measure (UJ ε)) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (d : ℝ) (w : H) (h : IsFdeg μ σ d) (hw : w ≠ 0) :
    fdegOf μ σ w = d := by
  unfold fdegOf
  obtain ⟨hd, hI⟩ := h
  obtain ⟨_, heq⟩ := hI w w w w
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have h1 : ∀ g : UJ ε, coefOn σ w w g * star (coefOn σ w w g) = ((‖coefOn σ w w g‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    first
    | (rw [RCLike.star_def, RCLike.mul_conj]; push_cast; rfl)
    | (rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl)
    | (rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl)
  simp_rw [h1] at heq
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at heq
  have key : ∫ g, ‖coefOn σ w w g‖ ^ 2 ∂μ = ‖w‖ ^ 4 / d := by
    have h2 : ((‖w‖ : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / (d : ℂ)) = ((‖w‖ ^ 4 / d : ℝ) : ℂ) := by
      push_cast
      ring
    first
    | exact_mod_cast heq.trans h2
    | (apply Complex.ofReal_injective; rw [heq]; push_cast; ring)
    | (apply Complex.ofReal_injective; rw [heq, ← h2])
  rw [key]
  field_simp
end PI.UnitaryGroupMassFormula.FdegHpk
