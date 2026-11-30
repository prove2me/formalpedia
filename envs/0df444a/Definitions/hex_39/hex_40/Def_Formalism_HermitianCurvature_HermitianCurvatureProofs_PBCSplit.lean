-- Prove2me | Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T20:38:26.395452+00:00
-- url     : https://prove2.me/theorems/39409846-491e-5907-b162-c03b95a567c0
-- title:
--   PBCSplit
-- statement:
--   Definitions and structural lemmas for PBCSplit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCSplit.lean

import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
structure GermData (Y : Finset H) (U P Q : Fin f → H × ℂ → H × ℂ → ℂ) (hat : Fin f → ℂ → H → H → ℂ) : Prop where
  blk : ∀ v (Xs : Finset ℂ), (∀ x ∈ Xs, x ≠ 0) → KB.BlockPSD (Y ×ˢ Xs) (Y ×ˢ Xs) (U v) (P v) (Q v)
  bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ v, ∀ h ∈ Y, ∀ x : ℂ, x ≠ 0 → ‖U v (h, x) (h, x)‖ ≤ B ∧ ‖Q v (h, x) (h, x)‖ ≤ B
  limQ : ∀ v, ∀ h ∈ Y, ∀ h' ∈ Y, ∀ σ : ℂ,
    Tendsto (fun x => Q v (h, x) (h', x + σ)) (cocompact ℂ) (𝓝 (hat v σ h h'))
  limP : ∀ v, ∀ h ∈ Y, ∀ h' ∈ Y, ∀ σ : ℂ,
    Tendsto (fun x => P v (h, x) (h', x + σ)) (cocompact ℂ) (𝓝 (hat v σ h h'))
  limPc : ∀ v, ∀ h ∈ Y, ∀ h' ∈ Y, ∀ σ : ℂ,
    Tendsto (fun x => conj (P v (h', x + σ) (h, x))) (cocompact ℂ) (𝓝 (hat v σ h h'))
section
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}
variable (Λ : AddSubgroup (crystallineComparison.V f)) (LIM : (Λ → ℂ) → ℂ)
def A0 (Y : Finset H) (κ : H → H → ℂ) (U P Q : Fin f → H × ℂ → H × ℂ → ℂ) (τ : crystallineComparison.V f) : ℂ :=
  LIM fun x : Λ => phiRG Y κ U P Q (x : crystallineComparison.V f) ((x : crystallineComparison.V f) + τ)
end
end
end Formalism.FourierDecayAlt.P.PBC


