-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PartialBesselProperness.qminor_TI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:05:26.473651+00:00
-- url     : https://prove2.me/submissions/7ba2bd18-d959-43f0-841b-c5a46f52ba26

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Theorems.hex_98.hex_e2.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_int_gI
import Theorems.hex_3d.hex_e6.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_foldT_TI
import Theorems.hex_fe.hex_f0.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_gI_sum
import Theorems.hex_49.hex_d4.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_int_comb
import Theorems.hex_17.hex_79.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_continuousOn
import Theorems.hex_67.hex_e8.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_smul
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_54.hex_f3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_complete
import Theorems.hex_f0.hex_56.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_b6.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_smul
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_e2.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_smul
import Theorems.hex_85.hex_d7.Thm_Formalism_FourierDecayAlt_P_PBG_qminor_foldT
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_6d.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_smul
import Theorems.hex_5f.hex_1e.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_smul
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_4b.hex_ca.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_complete
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
theorem _root_.solution (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) {Ψ : B.Mat k n → (Wq →L[ℂ] Wp)}
    (hΨ : CkOn ⊤ (GV k n) Ψ) {U : Set (B.Mat k n)} (hU : IsOpen U) (hv : VanishL Bj e Ψ U) {t : ℕ}
    (a b : Fin t → Fin (2 * n + k + 1)) (u : ℂ) {y : B.Mat k n} (hyU : y ∈ U) (hy : y ∈ GV k n) :
    Integrable (fun x => PBQ.cP Bj x • gI Bj e (qminorOp (EabH (Hpk k n)) a b u Ψ) x y) (PBQ.muXP Bj) ∧
      qminorOp (EabH (Hpk k n)) a b u (TI Bj e Ψ) y = TI Bj e (qminorOp (EabH (Hpk k n)) a b u Ψ) y := by
  have : CompleteSpace Wp := FiniteDimensional.complete ℂ Wp
  set ts : Equiv.Perm (Fin t) → List (ℂ × Fin (2 * n + k + 1) × Fin (2 * n + k + 1)) :=
    fun σ => List.ofFn fun j : Fin t => (u - ((j : ℕ) : ℂ), a (σ j), b j) with hts
  have hq : ∀ f : B.Mat k n → (Wq →L[ℂ] Wp), qminorOp (EabH (Hpk k n)) a b u f =
      fun g => ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℂ) • foldT (ts σ) f g :=
    fun f => funext fun g => Formalism.FourierDecayAlt.P.PBG.qminor_foldT a b u f g
  have hF := fun σ => foldT_TI Bj e hΨ hU hv (ts σ)
  have hI : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin t))),
      Integrable (fun x => PBQ.cP Bj x • gI Bj e (foldT (ts σ) Ψ) x y) (PBQ.muXP Bj) :=
    fun σ _ => int_gI Bj e (Formalism.FourierDecayAlt.P.B5.ckOn_continuousOn (hF σ).1) (hF σ).2.1 hyU hy
  have hfun : (fun x => PBQ.cP Bj x • gI Bj e (qminorOp (EabH (Hpk k n)) a b u Ψ) x y) = fun x =>
      (1 : ℂ) • ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℂ) • (PBQ.cP Bj x • gI Bj e (foldT (ts σ) Ψ) x y) := by
    funext x
    rw [hq, one_smul, gI_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact (integrable_finsetSum _ fun σ hσ => (hI σ hσ).smul ((Equiv.Perm.sign σ : ℤ) : ℂ)).smul (1 : ℂ)
  · have lhs : qminorOp (EabH (Hpk k n)) a b u (TI Bj e Ψ) y =
        ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℂ) • TI Bj e (foldT (ts σ) Ψ) y := by
      rw [Formalism.FourierDecayAlt.P.PBG.qminor_foldT]
      exact Finset.sum_congr rfl fun σ _ => by rw [(hF σ).2.2 y hyU hy]
    rw [lhs]
    unfold TI
    rw [hfun, int_comb _ 1 _ _ hI, one_smul]
end Formalism.FourierDecayAlt.P.PartialBesselProperness
