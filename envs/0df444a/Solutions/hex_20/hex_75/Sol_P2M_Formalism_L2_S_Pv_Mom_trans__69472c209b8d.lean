-- Prove2me | solution 1 for P2M_Formalism_L2_S_Pv_Mom_trans__69472c209b8d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:23:34.454504+00:00
-- url     : https://prove2.me/submissions/de82526a-edcd-4e8a-9435-4744a3e83f6a

import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Definitions.hex_b0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomTie
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Definitions.hex_2a.hex_a1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeGapDS
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_34.hex_59.Thm_Formalism_L2_SG_BesselSplit_beOp_add_left
import Theorems.hex_80.hex_16.Thm_Formalism_L2_SG_BesselSplit_beOp_add_right
import Theorems.hex_6f.hex_ef.Thm_Formalism_L2_SG_BesselSplit_beOp_smul_left
import Theorems.hex_4e.hex_59.Thm_Formalism_L2_SG_BesselSplit_beOp_smul_right
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.Mom
theorem _root_.solution (hS : SmoothIrred) {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
    {lam : Fin (2 * r + k + 1) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Mat k r → (H →L[ℂ] H)} {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ}
    {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [FiniteDimensional ℂ Vp]
    {π : Mat k r → (Vp →L[ℂ] Vp)} {μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
    (hlam : Formalism.QuantumDeterminants.IsHCParam lam) (hσ : IsDSHpk k r ε lam σ)
    {w : H} (hw : w ∈ smoothVecs (k := k) (r := r) σ) (hw0 : w ≠ 0)
    (htr : ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), σ x w ∈ smoothVecs (k := k) (r := r) σ)
    {v v' : H} (hv : v ∈ smoothVecs (k := k) (r := r) σ) (hv' : v' ∈ smoothVecs (k := k) (r := r) σ)
    (hI : ∀ v ∈ smoothVecs (k := k) (r := r) σ, ∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      Integrable (beInt σ π (psiGen k r z c) v v') (μW.prod μN))
    (hC1 : ∀ v' ∈ smoothVecs (k := k) (r := r) σ,
      IsCWCont (k := k) (r := r) σ (fun v => beOp μW μN σ π (psiGen k r z c) v v'))
    (hC2 : ∀ v ∈ smoothVecs (k := k) (r := r) σ,
      IsCWCont (k := k) (r := r) σ (fun v' => beOp μW μN σ π (psiGen k r z c) v v'))
    (hne : beOp μW μN σ π (psiGen k r z c) v v' ≠ 0) :
    ∃ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∃ x₀ ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r),
      beOp μW μN σ π (psiGen k r z c) (σ x w) (σ x₀ w) ≠ 0 := by
  have step1 : ∃ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), beOp μW μN σ π (psiGen k r z c) (σ x w) v' ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hne
    refine hS k r ε lam H σ hlam hσ w hw hw0 (Vp →L[ℂ] Vp)
      (fun y => beOp μW μN σ π (psiGen k r z c) y v') ?_ (Or.inl ?_) (hC1 v' hv') hcon v hv
    · intro y hy y' hy'
      exact beOp_add_left μW μN σ π _ (hI y hy v' hv') (hI y' hy' v' hv')
    · intro a y _
      exact beOp_smul_left μW μN σ π _ a y v'
  obtain ⟨x, hx, hne1⟩ := step1
  by_contra hcon
  push_neg at hcon
  apply hne1
  refine hS k r ε lam H σ hlam hσ w hw hw0 (Vp →L[ℂ] Vp)
    (fun y => beOp μW μN σ π (psiGen k r z c) (σ x w) y) ?_ (Or.inr ?_) (hC2 (σ x w) (htr x hx))
    (fun x₀ hx₀ => hcon x hx x₀ hx₀) v' hv'
  · intro y hy y' hy'
    exact beOp_add_right μW μN σ π _ (hI _ (htr x hx) y hy) (hI _ (htr x hx) y' hy')
  · intro a y _
    exact beOp_smul_right μW μN σ π _ a (σ x w) y
end Formalism.L2.S.Pv.Mom
