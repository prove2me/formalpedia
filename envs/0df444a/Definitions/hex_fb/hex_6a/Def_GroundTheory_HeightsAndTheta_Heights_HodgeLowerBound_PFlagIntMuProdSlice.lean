-- Prove2me | Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:39:08.647698+00:00
-- url     : https://prove2.me/theorems/fb6af6b8-c2fa-4983-9037-1cbc874087e9
-- title:
--   PFlag Int Mu Prod Slice
-- statement:
--   Definitions and structural lemmas for PFlag Int Mu Prod Slice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProdSlice.lean

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
namespace FlagIntMuProd
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
def sliceEmb (τ : Ψ) (i : Fin N) : Ψ × Fin N := (τ, i)
def glue (d : Ψ → (Fin N →₀ ℕ)) : Ψ × Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => d p.1 p.2
variable (N) in

def rhoOne : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => N - 1 - (i : ℕ)
variable (N) in

def flagIntOne (q : MvPolynomial (Fin N) ℚ) : ℚ :=
  ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℚ) * coeff (rhoOne N) (rename σ q)
end FlagIntMuProd
end GroundTheory.Heights₂.Heights.LowerBoundFree


