-- Prove2me | Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
-- name    : Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:59:07.927339+00:00
-- url     : https://prove2.me/theorems/c29da8c1-1322-45a7-82d7-593c666ab7af
-- title:
--   Tau Lattice Lattice Holds
-- statement:
--   Definitions and structural lemmas for Tau Lattice Lattice Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section TL
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {n : ℕ}
def du_f (φ : E →+* K) (x : Fin n → E) : Fin n → K := fun a => φ (x a)
def du_tl (φ : E →+* K) (L : Submodule (𝓞 E) (Fin n → E)) : Submodule (𝓞 K) (Fin n → K) :=
  Submodule.span (𝓞 K) (du_f φ '' (L : Set (Fin n → E)))
end TL
section DB
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def latticeTensorDualSpan (M : Submodule (𝓞 K) (Fin n → K)) : Submodule (𝓞 K) (Matrix (Fin n) (Fin n) K) :=
  Submodule.span (𝓞 K) {A | ∃ x ∈ M, ∃ φ ∈ dualFr M, A = Matrix.vecMulVec x φ}
end DB
section Cons
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {E : Type} [Field E] [NumberField E]
end Cons
section H
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable [StarRing K]
end H
section ES
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field K] [NumberField K] {n : ℕ}
end ES
end Formalism.L2.DIV


