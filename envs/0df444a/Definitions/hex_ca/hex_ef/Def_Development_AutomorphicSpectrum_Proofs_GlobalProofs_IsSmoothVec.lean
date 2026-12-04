-- Prove2me | Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:05:03.270241+00:00
-- url     : https://prove2.me/theorems/caefd911-3002-5671-8a06-605a0f46be41
-- title:
--   Is Smooth Vec
-- statement:
--   Definitions and structural lemmas for Is Smooth Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsSmoothVec.lean

import Mathlib
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_c2.hex_de.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Jets__IsPermissibleOfCentre_4e7783df260ef758
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd
open scoped InnerProductSpace ContDiff
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def mnorm (X : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ a, ∑ b, ‖X a b‖
def wt (g : Matrix (Fin n) (Fin n) ℂ) : ℝ := (gᴴ * g).trace.re
def IsSmoothVec (G : Set (Matrix (Fin n) (Fin n) ℂ)) (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H) : Prop :=
  ∃ F : (Fin n → Fin n → ℂ) → H, ContDiff ℝ ∞ F ∧ ∀ z, Matrix.of z ∈ G → π (Matrix.of z) v = F z
def WordBound (G : Set (Matrix (Fin n) (Fin n) ℂ)) (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ l : List (Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ l, X ∈ HCSS.lieOf G) →
    ‖l.foldr (dRep π) v‖ ≤ C ^ (l.length + 1) * l.length.factorial * (l.map mnorm).prod
def AlmostIsom (G : Set (Matrix (Fin n) (Fin n) ℂ)) (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : Prop :=
  ∃ (Q : H → H → ℂ) (m M a : ℝ), 0 < m ∧ 0 ≤ M ∧ 0 ≤ a ∧
    (∀ x y z, Q x (y + z) = Q x y + Q x z) ∧ (∀ (c : ℂ) x y, Q x (c • y) = c * Q x y) ∧
    (∀ x y, Q y x = star (Q x y)) ∧ (∀ x, m * ‖x‖ ^ 2 ≤ (Q x x).re) ∧ (∀ x y, ‖Q x y‖ ≤ M * ‖x‖ * ‖y‖) ∧
    ∀ X ∈ HCSS.lieOf G, ∀ (t : ℝ) (x : H),
      (Q (π (NormedSpace.exp (t • X)) x) (π (NormedSpace.exp (t • X)) x)).re ≤
        Real.exp (a * |t| * mnorm X) * (Q x x).re
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA
end


