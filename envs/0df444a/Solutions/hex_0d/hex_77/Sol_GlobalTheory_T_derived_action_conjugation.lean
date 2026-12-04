-- Prove2me | solution 1 for GlobalTheory.T.derived_action_conjugation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:27:43.365992+00:00
-- url     : https://prove2.me/submissions/14d7af40-b99b-4311-9a57-1cf17f155cbd

import Mathlib
import Definitions.hex_98.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionConjugation
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_d1.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionConjugationStatement
import Theorems.hex_87.hex_be.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_dRep_equivariant_06bc82f4d9ec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hG : IsLinRed G) (hrep : Formalism.QuantumDeterminants.IsCRepOn G π) {v : H} (hv : IsSmoothVec G π v) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ HCSS.lieOf G) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ G), π g (dRep π X v) = dRep π (g * X * g⁻¹) (π g v) := by
  first | exact @GlobalTheory.CompanionTheory.Hypotheses₂.HCA.dRep_equivariant | exact GlobalTheory.CompanionTheory.Hypotheses₂.HCA.dRep_equivariant | (intros; apply GlobalTheory.CompanionTheory.Hypotheses₂.HCA.dRep_equivariant <;> assumption)
end _root_.GlobalTheory.T
