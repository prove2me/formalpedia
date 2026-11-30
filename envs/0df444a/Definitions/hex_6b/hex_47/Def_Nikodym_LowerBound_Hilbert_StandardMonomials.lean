-- Prove2me | Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
-- name    : Nikodym_LowerBound_Hilbert_StandardMonomials
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:44:18.927061+00:00
-- url     : https://prove2.me/theorems/6b471bc4-f347-4429-aa91-3a1c2c5a95f8
-- title:
--   Standard Monomials
-- statement:
--   Definitions and structural lemmas for Standard Monomials, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
def leadingExponents (I : Ideal (MvPolynomial (Fin d) K)) : Set (Fin d →₀ ℕ) :=
  {α | ∃ f ∈ I, f ≠ 0 ∧ degLex.degree f = α}
def standardExponents (I : Ideal (MvPolynomial (Fin d) K)) : Set (Fin d →₀ ℕ) :=
  (leadingExponents I)ᶜ
variable {I : Ideal (MvPolynomial (Fin d) K)}
noncomputable def standardLE (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    Finset (Fin d →₀ ℕ) := by
  classical exact (exponentsLE d t).filter (· ∈ standardExponents I)
def standardSet (I : Ideal (MvPolynomial (Fin d) K)) : Set (Fin d → ℕ) :=
  {a | Finsupp.equivFunOnFinite.symm a ∈ standardExponents I}
end Nikodym.LowerBound


