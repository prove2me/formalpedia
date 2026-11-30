-- Prove2me | Definitions.hex_b4.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_IntegrandCont
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_IntegrandCont
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:08:16.138048+00:00
-- url     : https://prove2.me/theorems/b41c3d32-29ec-52a4-a816-6b6e609b8b97
-- title:
--   Integrand Cont
-- statement:
--   Definitions and structural lemmas for Integrand Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/NonnegNormSums/IntegrandCont.lean

import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_76.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KfinOfMemLowKSub
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped InnerProductSpace
noncomputable section
namespace PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
def DecInf (σ : Mx k r → (H →L[ℂ] H)) (a : ℝ) : Prop := PtDec σ a (fun v => IsKFinHpk (k := k) (r := r) σ v)
def VDK (σ : Mx k r → (H →L[ℂ] H)) (w0 v : H) : Prop :=
  v ∈ Formalism.MainNotions.BridgeLemma₄.DDsp σ w0 ∨ IsKFinHpk (k := k) (r := r) σ v
def BeConvAt (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (μW μN : Measure (Mt k r))
    (σ : Mx k r → (H →L[ℂ] H)) (w0 : H) : Prop :=
  (∀ u ∈ smoothVecs (k := k) (r := r) σ, ∀ v : H, VDK σ w0 v → Integrable (beF z c π σ u v) (μW.prod μN)) ∧
  (∀ v : H, VDK σ w0 v → ∀ x : Wp, IsCWCont (k := k) (r := r) σ (fun u => be z c π μW μN σ u v x)) ∧
  (∀ h ∈ UWset k r z, ∀ m ∈ Nset k r, ∀ u ∈ smoothVecs (k := k) (r := r) σ, ∀ v : H, VDK σ w0 v →
    be z c π μW μN σ (σ (h * m) u) v = (psi k r z c m • π h).comp (be z c π μW μN σ u v)) ∧
  (∀ h ∈ UWset k r z, ∀ m ∈ Nset k r, ∀ u : H, VDK σ w0 u → ∀ v ∈ smoothVecs (k := k) (r := r) σ,
    be z c π μW μN σ u (σ (h * m) v) =
      (be z c π μW μN σ u v).comp (ContinuousLinearMap.adjoint (psi k r z c m • π h))) ∧
  (∀ u : H, VDK σ w0 u → ∀ v ∈ smoothVecs (k := k) (r := r) σ,
    ContinuousLinearMap.adjoint (be z c π μW μN σ u v) = be z c π μW μN σ v u) ∧
  (∀ u ∈ smoothVecs (k := k) (r := r) σ, ∀ v : H, VDK σ w0 v →
    ContinuousOn (fun x => be z c π μW μN σ (σ x u) v) (UH (Hpk k r)))
instance fcMx : FirstCountableTopology (Mx k r) :=
  inferInstanceAs (FirstCountableTopology (Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → ℂ))
def finv (k r : ℕ) (a : ℝ) (x : Mx k r) : ℝ := Formalism.FourierDecayAlt.B.gN (Hpk k r * xᴴ * Hpk k r) ^ (a - 1)
end PI.WBL.Cv.BeC


