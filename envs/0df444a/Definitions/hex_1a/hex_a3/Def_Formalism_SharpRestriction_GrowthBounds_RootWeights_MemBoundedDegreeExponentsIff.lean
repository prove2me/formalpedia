-- Prove2me | Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T06:12:33.718053+00:00
-- url     : https://prove2.me/theorems/1aa3eddc-cef9-496f-96b1-434e7198163a
-- title:
--   Mem Bounded Degree Exponents Iff
-- statement:
--   Definitions and structural lemmas for Mem Bounded Degree Exponents Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MemBoundedDegreeExponentsIff.lean

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Classical in

def boundedDegreeExponents (σ : Type*) [Fintype σ] (c : ℕ) : Finset (σ → ℕ) :=
  (Fintype.piFinset fun _ : σ => range (4 * c + 1)).filter fun j => ∑ k, j k ≤ 4 * c
def asm_bin (σ : Type*) (k : σ) (j : ℕ) : MvPolynomial σ ℚ :=
  MvPolynomial.C ((j.factorial : ℚ)⁻¹) * ∏ i ∈ range j, (MvPolynomial.X k - MvPolynomial.C (i : ℚ))
def asm_f (p : ℕ) {σ : Type*} (t rho : σ → ℕ) (inv : Bool) (k : σ) (n : ℕ) : ℚ :=
  unitFn p ⟨t k, rho k, true, inv⟩ n * unitFn p ⟨t k, rho k, false, inv⟩ n
end Formalism.MainNotions.G.GLWeightTheory


