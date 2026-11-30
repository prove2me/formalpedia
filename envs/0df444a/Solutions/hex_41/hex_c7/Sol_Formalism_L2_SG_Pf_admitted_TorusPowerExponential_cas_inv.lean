-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.TorusPowerExponential.cas_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:16:28.686567+00:00
-- url     : https://prove2.me/submissions/2764d1bd-d376-4ceb-bd75-90e32e14846f

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_06.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_GenApplyEqZero
import Theorems.hex_c3.hex_52.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_gen_inG
import Theorems.hex_48.hex_b3.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_comb
import Theorems.hex_ed.hex_e6.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_dS_smul
import Theorems.hex_e0.hex_9b.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_dS_sum
import Theorems.hex_1d.hex_01.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_lin_single
import Theorems.hex_45.hex_17.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_dS_am
import Theorems.hex_9c.hex_fa.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_sum_rot
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
open Formalism.L2.SG.Pf.admitted.TorusPowerExponential
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
namespace Formalism.L2.SG.Pf.admitted.TorusPowerExponential
theorem _root_.solution (hC : Calc ε σ D) (hst : ∀ (g : UJ ε), ∀ v ∈ D, σ (umat g) v ∈ D) (g : UJ ε) {v : H}
    (hv : v ∈ D) : Cas ε σ (σ (umat g) v) = σ (umat g) (Cas ε σ v) := by
  have hw : σ (umat g) v ∈ D := hst g v hv
  have hD : ∀ q, dS σ (gen ε q) (σ (umat g) v) ∈ D := fun q => hC.mem _ (gen_inG ε q) _ hw

  have e1 : σ (umat g) (Cas ε σ v) = -∑ p, ∑ r, ∑ q, ((cf ε p * (zc g p r * zc g p q) : ℝ) : ℂ) •
      dS σ (gen ε r) (dS σ (gen ε q) (σ (umat g) v)) := by
    unfold Cas
    rw [map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have hg := gen_inG ε p
    have hpv := hC.mem _ hg v hv
    rw [map_smul, hC.conj g _ hg _ hpv, dS_am hC g p (hst g _ hpv), hC.conj g _ hg _ hv,
      dS_am hC g p hw, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dS_sum hC (gen_inG ε r) _ _ _ (fun q _ => hD q), Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    unfold cf
    push_cast
    ring
  have e2 : Cas ε σ (σ (umat g) v) = -∑ r, ∑ q, ∑ p, ((cf ε p * (zc g p r * zc g p q) : ℝ) : ℂ) •
      dS σ (gen ε r) (dS σ (gen ε q) (σ (umat g) v)) := by
    unfold Cas
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hg := gen_inG ε r
    have h1 : ∑ q, ((∑ p, cf ε p * zc g p q * zc g p r : ℝ) : ℂ) • dS σ (gen ε q) (σ (umat g) v) =
        ((cf ε r : ℝ) : ℂ) • dS σ (gen ε r) (σ (umat g) v) := by
      rw [← hC.lin _ _ hw, comb, lin_single hC r _ hw]
    rw [show ((wt r * sg ε r : ℝ) : ℂ) = ((cf ε r : ℝ) : ℂ) from rfl, ← dS_smul hC hg _ (hD r), ← h1,
      dS_sum hC hg _ _ _ (fun q _ => hD q)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    push_cast
    ring
  rw [e1, e2]
  congr 1
  exact (sum_rot (H := H) (ι := Fin n × Fin n) _).symm
end Formalism.L2.SG.Pf.admitted.TorusPowerExponential
