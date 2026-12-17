-- Prove2me | Definitions.hex_54.hex_d0.Def_FbddLow_NatTable
-- name    : FbddLow_NatTable
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T01:12:07.488843+00:00
-- url     : https://prove2.me/theorems/54d0b914-8940-51a0-b98d-f53ae6a12db3
-- title:
--   Natural-residue memoization for restricted branching programs
-- statement:
--   For a read-once branching program, zero-set $Z$, degree bound $d$ and positive modulus $p$, this module defines a three-dimensional $\mathbb F_2$ memo table indexed by node, degree, and a natural-number residue in $\mathrm{Fin}\,p$. It specifies the zero layer, next-layer recurrence, defaulting lookup, and residue shift using conditional subtraction and repeated doubling.
-- source:
--   Original P10 low-degree sparse-FBDD formalization using the public SparseBDD model https://prove2.me/definitions/84e421ab-4c17-590e-adbe-adf1cfc4211c .

import Definitions.hex_d2.hex_e1.Def_FbddLow_BitResidue
import Mathlib.Tactic.Ring
import Definitions.hex_6b.hex_49.Def_FbddLow_MemoTable

@[expose] public section

namespace FbddLow





/-- Same rectangular storage as `MemoLayer`; the residue axis is addressed
by canonical natural numbers rather than ZMod values. -/
def memoGetNat {s d p : ℕ}
    (T : MemoLayer) (j : Fin s) (k : Fin (d + 1)) (r : Fin p) : SparseBDD.F :=
  ((T.getD j.val #[]).getD k.val #[]).getD r.val 0

/-- Natural-number residue for the shifted monomial in one test-node update. -/
def memoShiftNat (p i : ℕ) (r : Fin p) : Fin p :=
  ⟨subResidue p r.val (powTwoResidue p i), by
    have hp : 0 < p := Fin.pos r
    exact subResidue_lt hp r.isLt (powTwoResidue_lt (p := p) (i := i) hp)⟩



/-- One fully Nat-residue array layer. Every slot uses bounded conditional
subtraction/addition and repeated doubling from `BitResidue`; no ZMod
arithmetic occurs in the executable recurrence. -/
def memoNextLayerNat {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n))
    (prev : MemoLayer) : MemoLayer :=
  Array.ofFn (fun j : Fin s =>
    Array.ofFn (fun k : Fin (d + 1) =>
      Array.ofFn (fun ri : Fin p =>
        match D.op j with
        | .out b => if b ∧ k.val = 0 ∧ ri.val = 0 then 1 else 0
        | .test i l u =>
            if i ∈ Z then memoGetNat prev l k ri else
              memoGetNat prev l k ri +
                if k.val = 0 then 0 else
                  let k' : Fin (d + 1) := ⟨k.val - 1, by omega⟩
                  let shifted := memoShiftNat p i.val ri
                  (memoGetNat prev l k' shifted +
                    memoGetNat prev u k' shifted))))

def memoLayersNat {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) : ℕ → MemoLayer
  | 0 => Array.ofFn (fun _j : Fin s =>
      Array.ofFn (fun _k : Fin (d + 1) =>
        Array.ofFn (fun _r : Fin p => 0)))
  | t + 1 =>
      let previous := memoLayersNat (d := d) (p := p) D Z t
      memoNextLayerNat (d := d) (p := p) D Z previous

























end FbddLow


