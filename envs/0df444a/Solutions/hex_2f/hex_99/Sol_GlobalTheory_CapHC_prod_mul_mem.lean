-- Prove2me | solution 1 for GlobalTheory.CapHC.prod_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:05:39.904809+00:00
-- url     : https://prove2.me/submissions/8f5c4814-8053-47aa-9844-c9f9336dbe9f

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.CapHC
open Formalism.REAL
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace GlobalTheory.CapHC
theorem _root_.solution (J : Submodule ℂ A) : ∀ (k : ℕ) (g : Fin k → A),
    (∀ i, (∀ y ∈ J, g i * y ∈ J) ∨ (∀ y, g i * y ∈ J)) → (∃ i, ∀ y, g i * y ∈ J) →
    ∀ z, (List.ofFn g).prod * z ∈ J := by
  intro k
  induction k with
  | zero => intro g _ h; obtain ⟨i, _⟩ := h; exact i.elim0
  | succ k ih =>
    intro g hg h z
    obtain ⟨i, hi⟩ := h
    rw [List.ofFn_succ, List.prod_cons, mul_assoc]
    by_cases h0 : ∀ y, g 0 * y ∈ J
    · exact h0 _
    · have hp : ∀ y ∈ J, g 0 * y ∈ J := (hg 0).resolve_right h0
      apply hp
      refine ih (fun j => g j.succ) (fun j => hg _) ?_ z
      cases i using Fin.cases with
      | zero => exact absurd hi h0
      | succ j => exact ⟨j, hi⟩
end GlobalTheory.CapHC
