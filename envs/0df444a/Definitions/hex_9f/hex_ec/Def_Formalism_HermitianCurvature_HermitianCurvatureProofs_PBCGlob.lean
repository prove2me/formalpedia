-- Prove2me | Definitions.hex_9f.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCGlob
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCGlob
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T19:53:21.921273+00:00
-- url     : https://prove2.me/theorems/9fec66a0-8316-5a18-bfaa-e1ba7fa1883f
-- title:
--   PBCGlob
-- statement:
--   Definitions and structural lemmas for PBCGlob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCGlob.lean

import Definitions.hex_3c.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCKer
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
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
def Good {f : ℕ} (x : crystallineComparison.V f) : Prop := ∀ v, x v ≠ 0
def blk {α : Type} (a w b : α → α → ℂ) : α ⊕ α → α ⊕ α → ℂ := fun x y =>
  match x, y with
    | .inl p, .inl q => a p q
    | .inl p, .inr q => w p q
    | .inr q, .inl p => conj (w p q)
    | .inr p, .inr q => b p q
variable {H : Type} {f : ℕ}
def phi (Y : Finset H) (κ : H → H → ℂ) (K : Fin f → H × ℂ → H × ℂ → ℂ) (x x' : crystallineComparison.V f) : ℂ :=
  ∑ h ∈ Y, ∑ h' ∈ Y, κ h h' * ∏ v, K v (h, x v) (h', x' v)
def phiR (Y : Finset H) (κ : H → H → ℂ) (U P Q : Fin f → H × ℂ → H × ℂ → ℂ) (x x' : crystallineComparison.V f) : ℂ :=
  phi Y κ U x x' - phi Y κ P x x' - conj (phi Y κ P x' x) + phi Y κ Q x x'
def locv (v : Fin f) : (H × crystallineComparison.V f) ⊕ (H × crystallineComparison.V f) → (H × ℂ) ⊕ (H × ℂ) :=
  Sum.map (fun p => (p.1, p.2 v)) (fun p => (p.1, p.2 v))
def hd : (H × crystallineComparison.V f) ⊕ (H × crystallineComparison.V f) → H := Sum.elim (fun p => p.1) (fun p => p.1)
def gblk (κ : H → H → ℂ) (U P Q : Fin f → H × ℂ → H × ℂ → ℂ) (x y : (H × crystallineComparison.V f) ⊕ (H × crystallineComparison.V f)) : ℂ :=
  κ (hd x) (hd y) * ∏ v, blk (U v) (P v) (Q v) (locv v x) (locv v y)
end
end Formalism.FourierDecayAlt.P.PBC


