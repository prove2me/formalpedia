-- Prove2me | solution 1 for GlobalTheory.BesselPeriodCompare.typings_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:16:30.359477+00:00
-- url     : https://prove2.me/submissions/e2789d0f-8425-488a-876f-992e2ee1c0b7

import Mathlib
import Definitions.hex_88.hex_13.Def_Formalism_PeriodIntegrals_BesselPeriodGGP
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_e0.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_FormalDegreeHaarQuotient
import Definitions.hex_d8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NodeGapNoncompact
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Theorems.hex_9d.hex_cb.Thm_GlobalTheory_BesselPeriodCompare_closedSubgroup_iff
import Theorems.hex_47.hex_1f.Thm_GlobalTheory_BesselPeriodCompare_isHaarOn_iff
import Theorems.hex_91.hex_9e.Thm_GlobalTheory_BesselPeriodCompare_isQuotMeas_iff
import Theorems.hex_79.hex_15.Thm_GlobalTheory_BesselPeriodCompare_equivariant_iff
import Theorems.hex_1e.hex_03.Thm_GlobalTheory_BesselPeriodCompare_symmetricMeasure_l2Norm_eq_resolutionL2
import Theorems.hex_19.hex_e4.Thm_GlobalTheory_BesselPeriodCompare_fdeg_eq
import Theorems.hex_63.hex_c1.Thm_GlobalTheory_BesselPeriodCompare_fdeg_eq_of_isDSHpk
import Theorems.hex_b9.hex_41.Thm_GlobalTheory_BesselPeriodCompare_closedS
import Theorems.hex_48.hex_44.Thm_GlobalTheory_BesselPeriodCompare_besselPeriod_iff
import Theorems.hex_2e.hex_b4.Thm_Formalism_FourierDecayAlt_P_B2x2_closedG
import Theorems.hex_1d.hex_38.Thm_Formalism_FourierDecayAlt_P_B2x2_closedN
import Theorems.hex_ca.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x3_closedW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselPeriodCompare
open Formalism.QuantumDeterminants (Mt lmulM Hpk UH Nset UWset Sset inWb Tz)
open Formalism.FourierDecayAlt.B2 (IsClosedSubgroup mulM invM)
open Formalism.FourierDecayAlt.P.B2x1
open GlobalTheory.IndefiniteRowSideFullHecke.FormalDegreeHaarQuotient (Mat leviW IsClosedMatGroup)
variable {k r : ℕ}
namespace GlobalTheory.BesselPeriodCompare
theorem _root_.solution :
    (∀ (k r : ℕ) (U : Set (Mat k r)), IsClosedMatGroup U → ∀ μ : Measure (Mt k r),
      PI.BesselPeriodGGP.IsHaarOn U μ ↔ GlobalTheory.IndefiniteRowSideFullHecke.FormalDegreeHaarQuotient.IsHaarOn U μ) ∧
    (∀ (k r : ℕ) (G S : Set (Mat k r)), IsClosedMatGroup G → S ⊆ G → ∀ μG μS ν : Measure (Mt k r),
      PI.BesselPeriodGGP.IsHaarOn G μG → PI.BesselPeriodGGP.IsHaarOn S μS →
      (PI.BesselPeriodGGP.IsQuotMeas μG μS ν ↔ GlobalTheory.IndefiniteRowSideFullHecke.FormalDegreeHaarQuotient.IsQuotRep G μG μS ν)) ∧
    (∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ),
      IsClosedMatGroup (UH (Hpk k r)) ∧ IsClosedMatGroup (UWset k r z) ∧ IsClosedMatGroup (Nset k r) ∧
        (inWb k r z → IsClosedMatGroup (Sset k r z))) ∧
    (∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
      (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (π : Mat k r → (Wp →L[ℂ] Wp)) (φ : Mat k r → Wp),
      PI.BesselPeriodGGP.IsSPsiEquiv z (PI.BesselPeriodGGP.psiGen k r z c) π φ ↔
        GlobalTheory.IndefiniteRowSideFullHecke.FormalDegreeHaarQuotient.IsEquivariant k r z c π φ) ∧
    (∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] (ν : Measure (Mt k r)) (φ : Mat k r → Wp),
      PI.BesselPeriodGGP.l2SG ν φ = GlobalTheory.IndefiniteRowSideFullHecke.FormalDegreeHaarQuotient.sectionL2NormSq ν φ) ∧
    (∀ (k r : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure (Mt k r))
      (σ : Mat k r → (H →L[ℂ] H)) (w : H),
      AEStronglyMeasurable (fun x : Mt k r => ⟪w, σ (Matrix.of x) w⟫_ℂ) μ →
      PI.BesselPeriodGGP.fdegH μ σ w = GlobalTheory.IndefiniteRowSideFullHecke.FormalDegreeHaarQuotient.formalDegreeAt μ σ w) ∧
    (∀ (k r : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ) (σ : Mat k r → (H →L[ℂ] H)),
      PI.UpqRep.IsDSHpk k r ε lam σ → ∀ μ : Measure (Mt k r),
      PI.BesselPeriodGGP.IsHaarOn (UH (Hpk k r)) μ → ∀ w : H,
      PI.BesselPeriodGGP.fdegH μ σ w = GlobalTheory.IndefiniteRowSideFullHecke.FormalDegreeHaarQuotient.formalDegreeAt μ σ w) ∧
    (PI.BesselPeriodGGP.BesselPeriodGGP ↔ GlobalTheory.IndefiniteRowSideFullHecke.FormalDegreeHaarQuotient.BesselPeriodNeZero) :=
  ⟨fun _ _ U hU μ => isHaarOn_iff ((closedSubgroup_iff U).mp hU) μ,
    fun _ _ G _ hG hSG _ _ ν h1 h2 =>
      isQuotMeas_iff ((closedSubgroup_iff G).mp hG) hSG h1.2.2.1 h2.2.2.1 h2.2.1 ν,
    fun k r z => ⟨(closedSubgroup_iff _).mpr (Formalism.FourierDecayAlt.P.B2x2.closedG k r),
      (closedSubgroup_iff _).mpr (Formalism.FourierDecayAlt.P.B2x3.closedW k r z),
      (closedSubgroup_iff _).mpr (Formalism.FourierDecayAlt.P.B2x2.closedN k r),
      fun hz => (closedSubgroup_iff _).mpr (closedS hz)⟩,
    fun _ _ _ _ _ z c π φ => equivariant_iff z c π φ,
    fun _ _ _ _ ν φ => symmetricMeasure_l2Norm_eq_resolutionL2 ν φ,
    fun _ _ _ _ _ μ σ w h => fdeg_eq μ σ w h,
    fun _ _ _ _ _ _ _ _ hσ _ hμ w => fdeg_eq_of_isDSHpk hσ hμ.2.2.1 w,
    besselPeriod_iff⟩
end GlobalTheory.BesselPeriodCompare
