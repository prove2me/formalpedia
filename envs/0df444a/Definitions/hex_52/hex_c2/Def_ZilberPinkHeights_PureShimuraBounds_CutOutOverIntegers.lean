-- Prove2me | Definitions.hex_52.hex_c2.Def_ZilberPinkHeights_PureShimuraBounds_CutOutOverIntegers
-- name    : ZilberPinkHeights_PureShimuraBounds_CutOutOverIntegers
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:02.483333+00:00
-- url     : https://prove2.me/theorems/52c2b59d-444c-5731-87de-794d6db1ca6e
-- title:
--   Cut out over the integers
-- statement:
--   A predicate saying a set is cut out on the cone by polynomials of bounded size, with an auxiliary algebraic number of bounded size.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:265

import Mathlib
import Definitions.hex_b4.hex_51.Def_ZilberPinkHeights_PureShimuraBounds_SizeAtMost
import Definitions.hex_0d.hex_3a.Def_ZilberPinkHeights_PureShimuraBounds_cone

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → Common.PureShimura.FrameMatrix L J₀ → ℂ)

def CutOutOverIntegers (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ SizeAtMost b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, SizeAtMost b P) ∧
      S = {J ∈ Common.PureShimura.hermitianDomain L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ cone L J₀ θ {J}, aeval (fun o => o.elim η x) P = 0}


