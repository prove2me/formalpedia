-- Prove2me | Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
-- name    : MoserTardos_LogTree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T04:38:06.639764+00:00
-- url     : https://prove2.me/theorems/c657415a-f578-43f2-bd8d-59756437e034
-- title:
--   Log Tree
-- statement:
--   Definitions and structural lemmas for Log Tree, from Juan Pablo Traverso Gianini (jtraverso/moser-tardos; see pinned Apache-2.0 LICENSE and source headers)'s pinned The Moser-Tardos theorem (algorithmic Lovasz Local Lemma) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/LogTree.lean

module
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MoserTardos
open Finset Pseudorandom
namespace Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
open Classical in
/-- The number of resamplings of the variable `i` among the first `r` steps. -/
noncomputable def nres (T : ι → ℕ → α) (i : ι) (r : ℕ) : ℕ :=
  ((range r).filter fun r' => ∃ e, I.logAt T r' = some e ∧ i ∈ I.vbl e).card
def Adj (a b : Option (Fin n)) : Prop := ∃ x y, a = some x ∧ b = some y ∧ x ∈ I.nbrIncl y
open Classical in
/-- The depth of step `r` in the witness tree of step `s` (`⊥` if `r` is not in the tree). -/
noncomputable def wd (T : ι → ℕ → α) (s r : ℕ) : WithBot ℕ :=
  if r = s then 0 else
    (Ioc r s).attach.sup fun u =>
      if I.Adj (I.logAt T r) (I.logAt T u.1) then wd T s u.1 + 1 else ⊥
termination_by s - r
decreasing_by
  have := mem_Ioc.1 u.2
  omega
variable (T : ι → ℕ → α) (s : ℕ)
def Mem (r : ℕ) : Prop := I.wd T s r ≠ ⊥
noncomputable def dp (r : ℕ) : ℕ := WithBot.unbotD 0 (I.wd T s r)
variable {T s}
noncomputable def lab (T : ι → ℕ → α) (j₀ : Fin n) (u : ℕ) : Fin n := (I.logAt T u).getD j₀
variable {j₀ : Fin n}
variable (T s) in
open Classical in
/-- The parent of a step of the tree: the first later step one level up. -/
noncomputable def par (r : ℕ) : Option ℕ :=
  if h : ∃ u, r < u ∧ u ≤ s ∧ I.Adj (I.logAt T r) (I.logAt T u) ∧ I.Mem T s u ∧
      I.Mem T s r ∧ I.dp T s r = I.dp T s u + 1 then some (Nat.find h) else none
variable (T s) in
/-- `u` is a descendant of `r` in the witness tree of `s`. -/
def IsDesc (u r : ℕ) : Prop := Relation.ReflTransGen (fun x y => I.par T s x = some y) u r
variable (T s) in
open Classical in
/-- The descendants of `r` (including `r`). -/
noncomputable def descF (r : ℕ) : Finset ℕ := (range (r + 1)).filter fun u => I.IsDesc T s u r
variable (T s) in
open Classical in
/-- The witness tree of `s` below the step `r` (with event `a`), as a tree of depth at most
`d + 1`. -/
noncomputable def build : (d : ℕ) → ℕ → (a : Fin n) → I.Tr (d + 1) a
  | 0, _, _ => (fun _ => none : (k : I.nbrIncl _) → Option (I.Tr 0 k))
  | d + 1, r, a => (fun k =>
      if h : ∃ u, I.par T s u = some r ∧ I.logAt T u = some k.1 then
        some (build d (Nat.find h) k) else none : (k : I.nbrIncl a) → Option (I.Tr (d + 1) k))
end Inst
end MoserTardos


