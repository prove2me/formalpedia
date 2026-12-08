-- Prove2me | Definitions.hex_b4.hex_51.Def_ZilberPinkHeights_PureShimuraBounds_SizeAtMost
-- name    : ZilberPinkHeights_PureShimuraBounds_SizeAtMost
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:12.448866+00:00
-- url     : https://prove2.me/theorems/b451cee5-0955-52ac-98df-6f377375b5a2
-- title:
--   Polynomial of bounded size
-- statement:
--   A predicate saying a polynomial over the integers has total degree and coefficient absolute values at most $R$.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:224

import Mathlib
import Definitions.hex_58.hex_a2.Def_Common_MixedShimura_Datum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights
namespace PureShimuraBounds
open MvPolynomial
variable {n : ℕ} (L : Common.PureShimura.LieLattice n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def SizeAtMost {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R


