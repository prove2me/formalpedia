-- Prove2me | Definitions.hex_27.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SmoothIrredBK
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SmoothIrredBK
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:27:47.621879+00:00
-- url     : https://prove2.me/theorems/275582c5-05b9-5040-a2b4-cc5c383887ae
-- title:
--   Smooth Irred BK
-- statement:
--   Definitions and structural lemmas for Smooth Irred BK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/SmoothIrredBK.lean

import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_0e.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_DifferentialAction_DifferentialActionLemma_DsigWSmul
import Definitions.hex_34.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHGlue
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Theorems.hex_f1.hex_dc.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_add
import Theorems.hex_02.hex_72.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_smul
import Theorems.hex_90.hex_84.Thm_Formalism_FourierDecayAlt_P_TranslationBesselVanishing_smooth_zero
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_22.hex_7e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_add
import Theorems.hex_d1.hex_51.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_smul
import Theorems.hex_9d.hex_67.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_smooth_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace Formalism.L2.S.Pv.SmoothIrredBK
open Formalism.QuantumDeterminants Formalism.MainNotions.S
def BKSimple : Prop :=
  ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)),
    IsHCParam lam → IsDSHpk k r ε lam σ → ∃ μG : Measure (Mt k r), IsHaarOn (UH (Hpk k r)) μG ∧
    ∀ w ∈ smoothVecs (k := k) (r := r) σ, w ≠ 0 → ∀ u ∈ smoothVecs (k := k) (r := r) σ,
    ∃ f : Mt k r → ℂ, ∀ W : List (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ), (∀ X ∈ W, InLieHpk k r X) →
      Integrable (fun x => f x • dsigW (k := k) (r := r) σ W (σ (Matrix.of x) w)) μG ∧
      dsigW (k := k) (r := r) σ W u = ∫ x, f x • dsigW (k := k) (r := r) σ W (σ (Matrix.of x) w) ∂μG
section Core
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {lam : Fin (2 * r + k + 1) → ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}
def smoothSub (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) : Submodule ℂ H where
  carrier := smoothVecs (k := k) (r := r) σ
  add_mem' := fun ha hb => Formalism.FourierDecayAlt.P.TranslationBesselVanishing.smooth_add ha hb
  zero_mem' := Formalism.FourierDecayAlt.P.TranslationBesselVanishing.smooth_zero
  smul_mem' := fun c _ hx => Formalism.FourierDecayAlt.P.TranslationBesselVanishing.smooth_smul c hx
end Core
def HCIrredAt {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)) : Prop :=
  ∀ w : H, PI.UpqRep.IsKFinHpk (k := k) (r := r) σ w → w ≠ 0 → ∀ u : H, PI.UpqRep.IsKFinHpk (k := k) (r := r) σ u →
    u ∈ Submodule.span ℂ {y : H | ∃ (W : List (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ))
      (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ), (∀ X ∈ W, InLieHpk k r X) ∧
      g ∈ UH (Hpk k r) ∩ (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set _) ∧ y = dsigW (k := k) (r := r) σ W (σ g w)}
def HCIrred : Prop :=
  ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)),
    IsHCParam lam → IsDSHpk k r ε lam σ → HCIrredAt (k := k) (r := r) σ
def BKOfIrred : Prop :=
  ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)),
    IsHCParam lam → IsDSHpk k r ε lam σ → HCIrredAt (k := k) (r := r) σ →
    ∃ μG : Measure (Mt k r), IsHaarOn (UH (Hpk k r)) μG ∧
    ∀ w ∈ smoothVecs (k := k) (r := r) σ, w ≠ 0 → ∀ u ∈ smoothVecs (k := k) (r := r) σ,
    ∃ f : Mt k r → ℂ, ∀ W : List (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ), (∀ X ∈ W, InLieHpk k r X) →
      Integrable (fun x => f x • dsigW (k := k) (r := r) σ W (σ (Matrix.of x) w)) μG ∧
      dsigW (k := k) (r := r) σ W u = ∫ x, f x • dsigW (k := k) (r := r) σ W (σ (Matrix.of x) w) ∂μG
end Formalism.L2.S.Pv.SmoothIrredBK


