-- Prove2me | Definitions.hex_5c.hex_3a.Def_P11BResult
-- name    : P11BResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:16:44.928852+00:00
-- url     : https://prove2.me/theorems/5c3a4c20-d197-5d88-817f-9daba9ceeec8
-- title:
--   Shared sparse residue channels
-- statement:
--   Source gates retain their possible residue sets; the target pool allows reuse of all earlier values. Gate count concerns binary arithmetic operations. Each finite channel table describes a polynomial decomposition, including zeros outside its syntactic support.
-- source:
--   P11, sparse residue compilation, 20261206T132200Z.

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Channels
open Polynomial Finset
abbrev F₂ := ZMod 2
abbrev P := Polynomial F₂
abbrev Gate := P × Finset ℕ
noncomputable section

def channelTerm (q r : ℕ) (A : P) : P := X ^ r * A.comp (X ^ q)
def join (q : ℕ) (S T : Finset ℕ) :=
  (S ×ˢ T).image fun p => (p.1+p.2)%q

/-- A straight-line program with shared gates. Each stored value carries
its syntactically propagated residue set, even in the presence of cancellation. -/
inductive Source (q k : ℕ) : Set Gate → ℕ → Prop
  | nil : Source q k ∅ 0
  | var {A n} : Source q k A n → Source q k (insert (X,{1}) A) (n+1)
  | lit {A n} (c : F₂) : Source q k A n → Source q k (insert (C c,{0}) A) (n+1)
  | add {A n f g S T} : Source q k A n → (f,S) ∈ A → (g,T) ∈ A →
      (S ∪ T).card ≤ k → Source q k (insert (f+g,S ∪ T) A) (n+1)
  | mul {A n f g S T} : Source q k A n → (f,S) ∈ A → (g,T) ∈ A →
      (join q S T).card ≤ k → Source q k (insert (f*g,join q S T) A) (n+1)

/-- The compressed circuit uses only constants, a variable, and binary
arithmetic gates on earlier shared outputs. The count is for arithmetic gates. -/
inductive Pool : Set P → ℕ → Prop
  | base : Pool {p | p = X ∨ ∃ c, p = C c} 0
  | add {A n f g} : Pool A n → f ∈ A → g ∈ A → Pool (insert (f+g) A) (n+1)
  | mul {A n f g} : Pool A n → f ∈ A → g ∈ A → Pool (insert (f*g) A) (n+1)

def Represents (q k : ℕ) (A : Set P) (p : P) (S : Finset ℕ) :=
  S.card ≤ k ∧ (∀ i ∈ S, i < q) ∧
    ∃ v : ℕ → P, (∀ i, v i ∈ A) ∧ (∀ i ∉ S, v i = 0) ∧
      (∑ i ∈ S, channelTerm q i (v i)) = p

def Compression : Prop := ∀ q k, 2≤q → 1≤k → ∀ G n, Source q k G n →
    ∃ A m, Pool A m ∧ m ≤ n*(3*k^2) ∧ ∀ p S, (p,S) ∈ G → Represents q k A p S
end
end Channels


