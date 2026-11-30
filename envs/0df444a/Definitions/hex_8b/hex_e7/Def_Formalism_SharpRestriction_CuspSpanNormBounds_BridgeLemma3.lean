-- Prove2me | Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:03:36.271304+00:00
-- url     : https://prove2.me/theorems/8be7a29b-ff92-572b-9809-6cb6cf72f90c
-- title:
--   Bridge Lemma3
-- statement:
--   Definitions and structural lemmas for Bridge Lemma3, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeLemma3.lean

import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_9d.hex_52.Thm_Formalism_FourierDecayAlt_P_B5_hsL_apply
import Theorems.hex_53.hex_68.Thm_Formalism_FourierDecayAlt_P_B7_hsL_apply
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_c2.hex_61.Thm_Formalism_FourierDecayAlt_P_G3_aux
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
section PartHU
open Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.B2x1
variable {k r : ℕ}
end Formalism.MainNotions.BridgeLemma₃
end
end PartHU
section PartRP
open Matrix
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.QuantumDeterminants Formalism.MainNotions.S
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section aux
variable {k r : ℕ}
def rp_Mid (k r : ℕ) (i : Fin (2 * r + k + 1)) : Prop := r ≤ i.val ∧ i.val < r + k
def rp_ι (k r : ℕ) (i : Fin k) : Fin (2 * r + k + 1) := ⟨r + i.val, by have := i.2; omega⟩
def rp_blk (k r : ℕ) (m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => m (rp_ι k r i) (rp_ι k r j)
def rp_Std (k r : ℕ) (m : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : Prop :=
  ∀ i, ¬ rp_Mid k r i → (∀ j, m i j = if i = j then 1 else 0) ∧ (∀ j, m j i = if j = i then 1 else 0)
end aux
end Formalism.MainNotions.BridgeLemma₃
end PartRP
section PartCal
open Matrix Filter Topology
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
abbrev cal_Ix (k r : ℕ) := Fin (2 * r + k + 1) × Fin (2 * r + k + 1)
def cal_Ew (w : List (cal_Ix k r)) (f : Mat k r → E) : Mat k r → E :=
  w.foldr (fun ab h => EabH (Hpk k r) ab.1 ab.2 h) f
def hermitianRealPartUnit (ab : cal_Ix k r) : Mat k r := hpart1 (Hpk k r) (Matrix.single ab.1 ab.2 1)
def hermitianImagPartUnit (ab : cal_Ix k r) : Mat k r := hpart2 (Hpk k r) (Matrix.single ab.1 ab.2 1)
def cal_mn (X : Mat k r) : ℝ := ∑ ab : cal_Ix k r, ‖X ab.1 ab.2‖
def cal_exp : List (Mat k r) → List (ℂ × List (cal_Ix k r))
  | [] => [(1, [])]
  | X :: v => (Finset.univ : Finset (cal_Ix k r)).toList.flatMap fun ab =>
      (cal_exp v).map fun cw => (X ab.1 ab.2 * cw.1, ab :: cw.2)
def cal_expE : List (cal_Ix k r) → List (ℂ × List (Mat k r))
  | [] => [(1, [])]
  | ab :: w => ((cal_expE w).map fun cv => (cv.1, hermitianRealPartUnit ab :: cv.2)) ++
      ((cal_expE w).map fun cv => (Complex.I * cv.1, hermitianImagPartUnit ab :: cv.2))
end Formalism.MainNotions.BridgeLemma₃
end
end PartCal
section PartCal2
open Matrix Filter Topology
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P
section Frob
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusNormedAddCommGroup
  Matrix.frobeniusNormedSpace Matrix.frobeniusNormedRing
end Frob
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Formalism.MainNotions.BridgeLemma₃
end
end PartCal2
section PartCCI
open Matrix Filter Topology
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P Formalism.MainNotions.S.TopsChoicePartA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.MainNotions.BridgeLemma₃
end
end PartCCI
section PartAdj0
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section cls
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def CCl (l : ℕ) (A : ℝ) (m : ℕ) (F : Mat k r → E) (c : ℝ) : Prop :=
  CkOn (m : ℕ∞) (GV k r) F ∧
  ∀ u v : List (Mat k r), (∀ X ∈ u, unitLie k r X) → (∀ X ∈ v, unitLie k r X) → u.length ≤ l → u.length + v.length ≤ m →
    ∀ g ∈ GV k r, gN g ^ A * ‖dLR u v F g‖ ≤ c
def InCCl (l : ℕ) (A : ℝ) (m : ℕ) (F : Mat k r → E) : Prop := ∃ c, CCl l A m F c
end cls
section poly
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def PolyCoefl (D : RealPlaceData k r Wp Wq) (l : ℕ) (ε d : ℝ) (m : ℕ) (Θ : DiffOp k r Wp Wq) : Prop :=
  ∀ T ∈ Θ, ∃ C : ℝ, ∀ u v : List (Mat k r), (∀ X ∈ u, unitLie k r X) → (∀ X ∈ v, unitLie k r X) → u.length ≤ l →
    u.length + v.length ≤ m → ∀ g ∈ GV k r, ε ≤ Gf k r D.z D.z' g →
      ‖dLR u v T.coef g‖ ≤ C * gN g ^ d ∧ ‖dLR u v T.coefAdj g‖ ≤ C * gN g ^ d
end poly
open Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
def AAdegS (L : Lev) (ε Dg : ℝ) (d : ℕ) (Θ : L.GF → L.GF) : Prop :=
  ∃ (N : ℕ) (ws : Fin N → List (Fin (2 * L.r + (L.k0 + 1) + 1) × Fin (2 * L.r + (L.k0 + 1) + 1)))
    (a : Fin N → TopsChoicePartA.Mat L.k0 L.r → (L.Hom →L[ℂ] L.Hom)),
    (∀ j, (ws j).length ≤ d) ∧
    (∀ j, ∃ U : Set (TopsChoicePartA.Mat L.k0 L.r), IsOpen U ∧
      UH (Hpk (L.k0 + 1) L.r) ∩ {g | 0 < Gf (L.k0 + 1) L.r L.z L.z' g} ⊆ U ∧ ContDiffOn ℝ ∞ (a j) U) ∧
    (∀ j, ∀ w : List (Fin (2 * L.r + (L.k0 + 1) + 1) × Fin (2 * L.r + (L.k0 + 1) + 1)), w.length ≤ d + 5 →
      ∃ C : ℝ, ∀ g ∈ UH (Hpk (L.k0 + 1) L.r), ε ≤ Gf (L.k0 + 1) L.r L.z L.z' g →
        ‖L.EwordV w (a j) g‖ ≤ C * (1 + Lev.matNorm g) ^ Dg) ∧
    ∀ F : L.GF, SmoothOnH (Hpk (L.k0 + 1) L.r) F → ∀ g ∈ UH (Hpk (L.k0 + 1) L.r),
      0 < Gf (L.k0 + 1) L.r L.z L.z' g → Θ F g = ∑ j, a j g (L.Eword (ws j) F g)
def LemmaBAdjS (CB : ℝ) : Prop :=
  ∀ L : Lev, L.Std → ∀ u u', L.HC u u' → ∀ μG : Measure (Mt (L.k0 + 1) L.r), Formalism.MainNotions.S.IsHaarOn (UH (Hpk (L.k0 + 1) L.r)) μG →
    ∀ Θ Θs : L.GF → L.GF, Θ ∈ L.AA → Θs ∈ L.AA →
      (∀ F F' : L.GF, SmoothOnH (Hpk (L.k0 + 1) L.r) F → SmoothOnH (Hpk (L.k0 + 1) L.r) F' →
        HasCompactSupport F → HasCompactSupport F' → (∃ ε : ℝ, 0 < ε ∧ SuppGe L ε F ∧ SuppGe L ε F') →
        ∫ x, Formalism.MainNotions.S.hsInner (Θ F (Matrix.of x)) (F' (Matrix.of x)) ∂μG =
          ∫ x, Formalism.MainNotions.S.hsInner (F (Matrix.of x)) (Θs F' (Matrix.of x)) ∂μG) →
    ∀ (ε Dg : ℝ) (d : ℕ), 0 < ε → 0 ≤ Dg → AAdegS L ε Dg d Θ → AAdegS L ε Dg d Θs →
    ∀ (A : ℝ) (mm : ℕ), Big CB L 0 A mm → ∀ h : L.Haar, h.Ok →
      ∀ F F' : L.GF, SmoothOnH (Hpk (L.k0 + 1) L.r) F → SmoothOnH (Hpk (L.k0 + 1) L.r) F' →
        L.CC (A + Dg) (mm + d) F → L.CC (A + Dg) (mm + d) F' → SuppGe L ε F → SuppGe L ε F' →
        lbeta L h (Θ F) F' = lbeta L h F (Θs F')
end Formalism.MainNotions.BridgeLemma₃
end
end PartAdj0
section PartAdj1
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
section partA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end partA
section partB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.B5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end partB
section partC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end partC
end Formalism.MainNotions.BridgeLemma₃
end
end PartAdj1
section PartAdj2a
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
def dimensionReal (k r : ℕ) : ℝ := ((2 * r + k + 1 : ℕ) : ℝ)
end Formalism.MainNotions.BridgeLemma₃
end
end PartAdj2a
section PartAdj2b
open Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def hsColumnsInverse : PiLp 2 (fun _ : Fin (Module.finrank ℂ Wq) => Wp) →L[ℂ] (Wq →L[ℂ] Wp) :=
  ∑ i, (ContinuousLinearMap.smulRightL ℂ Wq Wp (innerSL ℂ (stdOrthonormalBasis ℂ Wq i))).comp
    (PiLp.proj 2 (fun _ : Fin (Module.finrank ℂ Wq) => Wp) i)
theorem hs_columns_inverse_apply (y : PiLp 2 (fun _ : Fin (Module.finrank ℂ Wq) => Wp)) (x : Wq) :
    hsColumnsInverse y x = ∑ i, ⟪stdOrthonormalBasis ℂ Wq i, x⟫_ℂ • y i := by
  simp [hsColumnsInverse]
theorem hs_columns_inverse_left_inv (A : Wq →L[ℂ] Wp) : hsColumnsInverse (hsVec A) = A := by
  ext x
  rw [hs_columns_inverse_apply]
  conv_rhs => rw [← (stdOrthonormalBasis ℂ Wq).sum_repr' x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl
theorem hs_columns_right_inv (y : PiLp 2 (fun _ : Fin (Module.finrank ℂ Wq) => Wp)) : hsVec (hsColumnsInverse y) = y := by
  ext i
  show hsColumnsInverse y (stdOrthonormalBasis ℂ Wq i) = y i
  rw [hs_columns_inverse_apply]
  have h := (stdOrthonormalBasis ℂ Wq).orthonormal
  simp [orthonormal_iff_ite.1 h]
def hsAdjoint (T : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp) :=
  haveI : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  hsColumnsInverse.comp ((ContinuousLinearMap.adjoint ((B5.hsL (Wp := Wp) (Wq := Wq)).comp (T.comp hsColumnsInverse))).comp
    (B5.hsL (Wp := Wp) (Wq := Wq)))
theorem hs_inner_adjoint_identity (T : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) (A B : Wq →L[ℂ] Wp) :
    hsInner (T A) B = hsInner A (hsAdjoint T B) := by
  have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  unfold hsInner hsAdjoint
  simp only [ContinuousLinearMap.comp_apply, B5.hsL_apply, hs_columns_right_inv]
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearMap.comp_apply, B5.hsL_apply, hs_columns_inverse_left_inv]
theorem hs_adjoint_add (S T : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) : hsAdjoint (S + T) = hsAdjoint S + hsAdjoint T := by
  have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  unfold hsAdjoint
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, map_add]
theorem hs_adjoint_real_smul (c : ℝ) (T : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) : hsAdjoint (c • T) = c • hsAdjoint T := by
  have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  have e : ∀ (X : (Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)), c • X = (c : ℂ) • X := fun X => by
    ext; simp
  rw [e, e]
  unfold hsAdjoint
  simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, map_smulₛₗ, Complex.conj_ofReal]
def hsAdjointRealLinear : ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) →L[ℝ] ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp)) :=
  LinearMap.toContinuousLinearMap
    { toFun := hsAdjoint
      map_add' := hs_adjoint_add
      map_smul' := fun c T => by simpa using hs_adjoint_real_smul c T }
end Formalism.MainNotions.BridgeLemma₃
end
end PartAdj2b
section PartAdj2
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section core
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
open Classical in

def wordOperatorTerm (c : ℂ) (a : Mat k r → ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp))) (v : List (Mat k r)) : DTerm k r Wp Wq where
  coef := fun g => c • a g
  coefAdj := fun g => hsAdjointRealLinear (c • a g)
  word := if (∀ X ∈ v, inLie k r X) then v else []
  word_lie := by
    split_ifs with h
    · exact h
    · simp
  adj_id := fun x A B => hs_inner_adjoint_identity _ A B
def wordOperator {N : ℕ} (ws : Fin N → List (cal_Ix k r)) (a : Fin N → Mat k r → ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp))) :
    DiffOp k r Wp Wq :=
  (List.finRange N).flatMap fun j => (cal_expE (ws j)).map fun cv => wordOperatorTerm cv.1 (a j) cv.2
end core
section packet
open Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
end packet
end Formalism.MainNotions.BridgeLemma₃
end
end PartAdj2
section PartAdj3
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section gen
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def invariantWordDerivative (w : List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) (f : Mat k r → E) : Mat k r → E :=
  w.foldr (fun ab f => EabH (Hpk k r) ab.1 ab.2 f) f
end gen
section adj
open Formalism.FourierDecayAlt.P
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end adj
section helpers
open Formalism.FourierDecayAlt.P
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end helpers
section core
open Formalism.FourierDecayAlt.P
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def invariantWordOperator {N : ℕ} (ws : Fin N → List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1)))
    (b : Fin N → Mat k r → ((Wq →L[ℂ] Wp) →L[ℂ] (Wq →L[ℂ] Wp))) (F : Mat k r → (Wq →L[ℂ] Wp)) (g : Mat k r) :
    Wq →L[ℂ] Wp :=
  ∑ j, b j g (invariantWordDerivative (ws j) F g)
end core
section core2
open Formalism.FourierDecayAlt.P
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end core2
section core3
open Formalism.FourierDecayAlt.P
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end core3
section packet
open Formalism.FourierDecayAlt.P Formalism.MainNotions.S.TopsChoicePartA
end packet
end Formalism.MainNotions.BridgeLemma₃
end
end PartAdj3
section PartAdj6a
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end Formalism.MainNotions.BridgeLemma₃
end
end PartAdj6a
section PartCont
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.MainNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.BridgeLemma₅
end Formalism.MainNotions.BridgeLemma₃
end PartCont
section PartAdj6bP
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.BridgeLemma₅
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.MainNotions.BridgeLemma₃
end
end PartAdj6bP
section PartRad0
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section gen
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def invariantWordDerivativeLocal (w : List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) (f : Mat k r → E) : Mat k r → E :=
  w.foldr (fun ab f => EabH (Hpk k r) ab.1 ab.2 f) f
end gen
section adj
open Formalism.FourierDecayAlt.P
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end adj
section helpers
open Formalism.FourierDecayAlt.P
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end helpers
end Formalism.MainNotions.BridgeLemma₃
end
end PartRad0
section PartRad1
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def rd_Dom (D : RealPlaceData k r Wp Wq) (A : ℝ) (V : Set (Mat k r)) (Φ : SS k r → ℝ) : Prop :=
  Integrable Φ D.μSS ∧ ∀ g ∈ V, g ∈ GV k r → ∀ p, D.inSS p → gN (sgs p g) ^ (-A) ≤ Φ p
def rd_Dec (A c : ℝ) (f : Mat k r → (Wq →L[ℂ] Wp)) : Prop :=
  ContinuousOn f (GV k r) ∧ ∀ g ∈ GV k r, gN g ^ A * ‖f g‖ ≤ c
def rd_hsF (B : Wq →L[ℂ] Wp) : (Wq →L[ℂ] Wp) →L[ℂ] ℂ := (innerSL ℂ (hsVec B)).comp B5.hsL
end Formalism.MainNotions.BridgeLemma₃
end
end PartRad1
section PartRad2
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end Formalism.MainNotions.BridgeLemma₃
end
end PartRad2
section PartRad3
open Matrix MeasureTheory Filter Topology
open scoped ContDiff ENNReal ComplexConjugate
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def rd_OrbDom (C : ℝ) : Prop :=
  ∀ L : Lev, L.Std → ∀ h : L.Haar, h.Ok → ∀ A : ℝ,
    C * ((L.r : ℝ) + 1) ^ 4 * ((2 * L.r + L.k0 + 2 : ℕ) : ℝ) ^ 3 ≤ A →
    ∀ g₀ ∈ UH (Hpk (L.k0 + 1) L.r), 0 < Gf (L.k0 + 1) L.r L.z L.z' g₀ →
      (∀ l, Dmin (L.k0 + 1) L.r L.z L.z' g₀ l ≠ 0) →
      ∃ (V : Set (TopsChoicePartA.Mat L.k0 L.r)) (Φ : SS (L.k0 + 1) L.r → ℝ), IsOpen V ∧ g₀ ∈ V ∧
        Integrable Φ ((h.μW.prod h.μN).prod (h.μW'.prod h.μN)) ∧
        ∀ g ∈ V, g ∈ UH (Hpk (L.k0 + 1) L.r) → ∀ p : SS (L.k0 + 1) L.r,
          (Matrix.of p.1.1 : TopsChoicePartA.Mat L.k0 L.r) ∈ UWset (L.k0 + 1) L.r L.z →
          (Matrix.of p.1.2 : TopsChoicePartA.Mat L.k0 L.r) ∈ Nset (L.k0 + 1) L.r →
          (Matrix.of p.2.1 : TopsChoicePartA.Mat L.k0 L.r) ∈ UWset (L.k0 + 1) L.r L.z' →
          (Matrix.of p.2.2 : TopsChoicePartA.Mat L.k0 L.r) ∈ Nset (L.k0 + 1) L.r →
          gN ((Matrix.of p.1.1 : TopsChoicePartA.Mat L.k0 L.r)⁻¹ * (Matrix.of p.1.2 : TopsChoicePartA.Mat L.k0 L.r)⁻¹ * g *
            Matrix.of p.2.2 * Matrix.of p.2.1) ^ (-A) ≤ Φ p
end Formalism.MainNotions.BridgeLemma₃
end
end PartRad3
section PartOrb0
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def od_GaussEx : Prop :=
  ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ), ∀ g ∈ GV k r,
    (∀ l : Fin (r + 2), l.val ≤ r → Dmin k r z z' g l ≠ 0) →
    ∃ ν ∈ Nset k r, ∃ ν' ∈ Nset k r, ∃ (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
      (∀ a, c a ≠ 0) ∧ μᴴ * Hb k * μ = Hb k ∧ g = ν⁻¹ * bigCell k r c μ * ν'
def od_ColBound : Prop :=
  ∀ (k r : ℕ), ∀ m ∈ Nset k r, ∀ n' ∈ Nset k r, ∀ (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (u : Fin (2 * r + k + 1)) (a : Fin r),
    ‖m u (esI k r a)‖ * ∏ b : Fin r with b.val ≤ a.val, ‖c b‖ ≤
      ((a.val + 1).factorial : ℝ) * gN (m * bigCell k r c μ * n') ^ (a.val + 1)
def od_NBound : Prop :=
  ∀ (k r : ℕ), ∃ K : ℝ, ∀ m ∈ Nset k r, ∀ R : ℝ, 1 ≤ R → (∀ (u : Fin (2 * r + k + 1)) (a : Fin r), ‖m u (esI k r a)‖ ≤ R) →
    gN m ≤ K * R ^ (r + 1)
def od_NInt : Prop :=
  ∀ (k r : ℕ) (μN : Measure (Mt k r)) (B : ℝ), IsHaarOn (Nset k r) μN → AB k r ≤ B →
    (∫⁻ n : Mt k r, ENNReal.ofReal (gN (Matrix.of n) ^ (-B)) ∂μN) < ∞
end Formalism.MainNotions.BridgeLemma₃
end
end PartOrb0
section PartOrbGD
open Matrix MeasureTheory
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
def gd_min (k r : ℕ) (g : Mat k r) (l : ℕ) (hl : l ≤ r) : ℂ :=
  (Matrix.of fun a b : Fin l => g (esI k r ⟨a.val, by omega⟩) (eI k r ⟨b.val, by omega⟩)).det
section step
variable (k r' : ℕ) (c : ℂ) (g₁ : Mat k r')
end step
def gd_P (k r : ℕ) : Prop :=
  ∀ g ∈ GV k r, (∀ (l : ℕ) (hl : l ≤ r), gd_min k r g l hl ≠ 0) →
    ∃ ν ∈ Nset k r, ∃ ν' ∈ Nset k r, ∃ (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
      (∀ a, c a ≠ 0) ∧ μᴴ * Hb k * μ = Hb k ∧ g = ν⁻¹ * bigCell k r c μ * ν'
end Formalism.MainNotions.BridgeLemma₃
end
end PartOrbGD
section PartOrbCB
open Matrix MeasureTheory
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}
def cb_up (a : Fin r) (t : Fin (a.val + 1)) : Fin r := ⟨t.val, Nat.lt_of_lt_of_le t.isLt a.isLt⟩
def cb_J (k : ℕ) (a : Fin r) (t : Fin (a.val + 1)) : Fin (2 * r + k + 1) := eI k r (cb_up a t)
def cb_Js (k : ℕ) (a : Fin r) (t : Fin (a.val + 1)) : Fin (2 * r + k + 1) := esI k r (cb_up a t)
def cb_I (k : ℕ) (a : Fin r) (u : Fin (2 * r + k + 1)) (t : Fin (a.val + 1)) : Fin (2 * r + k + 1) :=
  if t.val < a.val then esI k r (cb_up a t) else u
end Formalism.MainNotions.BridgeLemma₃
end
end PartOrbCB
section PartOrbNB
open Matrix
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
variable {k r : ℕ}
def nb_U (w : Mat k r) : Matrix (Fin r) (Fin r) ℂ := fun i p => w (eI k r i) (eI k r p)
end Formalism.MainNotions.BridgeLemma₃
end
end PartOrbNB
section PartOrbNI
open Matrix MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
def ni_f (k r : ℕ) (B : ℝ) (g : Mt k r) : ℝ≥0∞ := ENNReal.ofReal (gN (Matrix.of g : Mat k r) ^ (-B))
end Formalism.MainNotions.BridgeLemma₃
end
end PartOrbNI
section PartOrbOD1
open Matrix MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def od_BigCellInv : Prop :=
  ∀ (k r : ℕ) (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ), (∀ a, c a ≠ 0) → μᴴ * Hb k * μ = Hb k →
    (bigCell k r c μ)⁻¹ = bigCell k r (fun a => star (c a)) μ⁻¹
variable {k r : ℕ}
def od_nn (k r : ℕ) : ℝ := ((2 * r + k + 1 : ℕ) : ℝ)
end Formalism.MainNotions.BridgeLemma₃
end
end PartOrbOD1
section PartOrbOD2
open Matrix MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
end Formalism.MainNotions.BridgeLemma₃
end
end PartOrbOD2
section PartOrbOD
open Matrix MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
end Formalism.MainNotions.BridgeLemma₃
end
end PartOrbOD
section PartPX
namespace Formalism.MainNotions.BridgeLemma₃
open Formalism.MainNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.BridgeLemma₅
end Formalism.MainNotions.BridgeLemma₃
end PartPX


