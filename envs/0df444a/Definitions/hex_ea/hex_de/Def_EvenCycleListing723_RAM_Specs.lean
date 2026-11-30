-- Prove2me | Definitions.hex_ea.hex_de.Def_EvenCycleListing723_RAM_Specs
-- name    : EvenCycleListing723_RAM_Specs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:28:50.63724+00:00
-- url     : https://prove2.me/theorems/eadea118-72de-4671-a622-af47b9a37700
-- title:
--   Specifications of the listing program's procedures
-- statement:
--   Pre/postconditions and step bounds of every elementary procedure (table construction, adjacency arrays, root selection, deletion, breadth-first search, layer assignment, pruning, out-lists, depth-first search, first-row test, canonical emission), with the mixed-radix description of the coloring family.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_72.hex_87.Def_EvenCycleListing723_RAM_Inv

set_option autoImplicit false

/-!
# Specifications of the procedures of `prog`

Each `S_*` is a `Prop`; the files `Solutions/RAM/P/*.lean` prove them.  Costs are generous:
`K` steps per elementary loop iteration.
-/

namespace ECL
open Light EvenCycleListing723.Main M

def K : ℕ := 10000

/-! ## Digits of the family index (mixed radix, digit 0 most significant) -/

/-- Base of digit `j`: bit positions `< L` for the first `s-1` digits, colors `< s` after. -/
def base (kk L j : ℕ) : ℕ := if j < sC kk - 1 then L else sC kk

/-- Product of the bases of digits `j, …, nDig-1`. -/
def blk (kk L : ℕ) (j : ℕ) : ℕ := ∏ i ∈ Finset.Ico j (nDig kk), base kk L i

/-- Product of `base + 1` over digits `j, …` (bounds the enumeration tree). -/
def blk1 (kk L : ℕ) (j : ℕ) : ℕ := ∏ i ∈ Finset.Ico j (nDig kk), (base kk L i + 1)

/-- The digit vector that agrees with `d` below `j` and spells `t` in digits `j, …, nDig-1`. -/
def extend (kk L : ℕ) (d : ℕ → ℕ) (j t : ℕ) : ℕ → ℕ :=
  fun i => if i < j then d i else (t / blk kk L (i + 1)) % base kk L i

/-- The coloring of a digit vector: key = bits of `v` at the positions `d 0, …, d (s-2)`,
color = digit `s-1+key`. -/
def colorOf (kk : ℕ) (d : ℕ → ℕ) (v : ℕ) : ℕ :=
  d (sC kk - 1 + ∑ i ∈ Finset.range (sC kk - 1), if Nat.testBit v (d i) then 2 ^ i else 0)

/-- The family produced by `initFam`. -/
def famF (kk L : ℕ) : ℕ → ℕ → ℕ := fun ci v => colorOf kk (extend kk L (fun _ => 0) 0 ci) v

/-! ## Graph quantities -/

/-- Exploration of one round: degrees over the ball of radius `k-1`. -/
noncomputable def Xr {n : ℕ} (G : SimpleGraph (Fin n)) (kk : ℕ) (A : Finset (Fin n)) (u : Fin n) : ℕ :=
  ∑ v ∈ ball G A u (kk - 1), (neighbors G A v).card

/-- The root chosen by `findRoot`: the `chooseRoot` vertex if its degree is at least 2, else `n`. -/
noncomputable def rootVal {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : ℕ :=
  match chooseRoot G A with
  | some u => if 2 ≤ (neighbors G A u).card then u.val else n
  | none => n

/-- Lists of length `m` over `Fin n`, as a finset. -/
noncomputable def listsLen (n m : ℕ) : Finset (List (Fin n)) :=
  Finset.univ.image fun f : Fin m → Fin n => List.ofFn f

section emitted
variable {n : ℕ} (G : SimpleGraph (Fin n)) (kk : ℕ) (F : ℕ → ℕ → ℕ) (ci : ℕ) (A : Finset (Fin n))
  (u : Fin n)

/-- Completions from `x`: layered paths from `x` to the last layer. -/
noncomputable def compsFrom (x : Fin n) : Finset (List (Fin n)) := by
  classical
  exact (listsLen n (sC kk + 1 - layv G kk F ci A u x)).filter fun q =>
    q.head? = some x ∧ List.IsChain (ledge G kk F ci A u) q

/-- What `dfs` emits from `x` after the prefix `pre` (the path without the root). -/
noncomputable def emDfs (pre : List (Fin n)) (x : Fin n) : Finset (List (Fin n)) := by
  classical
  exact ((compsFrom G kk F ci A u x).filter fun q => isFirst F ci (pre ++ q)).image
    fun q => canonical (u :: (pre ++ q))

/-- Full layered paths (without the root). -/
noncomputable def fullPaths : Finset (List (Fin n)) := by
  classical
  exact (listsLen n (sC kk)).filter fun q => IsFull G kk F ci A u q

/-- What one coloring round emits. -/
noncomputable def emCol : Finset (List (Fin n)) := by
  classical
  exact ((fullPaths G kk F ci A u).filter fun q => isFirst F ci q).image
    fun q => canonical (u :: q)

end emitted

/-- The out-list of `x` in memory. -/
def outList (n : ℕ) (m : ℕ → ℤ) (x : ℕ) : List ℤ :=
  (List.range (ar n m 9 x).toNat).map fun j => ar n m 8 (x * n + j)

/-! ## Specifications -/

open Classical

variable (c : Ctx) (G : SimpleGraph (Fin c.n))

local notation "n" => c.n
local notation "kk" => c.kk
local notation "s" => sC c.kk
local notation "L" => Lof c.n
local notation "NF" => NFof c.kk c.n

/-- 1. initL. -/
def S_initL : Prop :=
  SpecP c 0 (initLB kk) [] (fun _ => True) (fun _ => K * (n + nDig kk + 2))
    (fun m m' _ => Same n [13] m m' ∧ ar n m' 13 0 = L ∧ ar n m' 13 1 = NF ∧
      ∀ i, i ≠ 0 → i ≠ 1 → ar n m' 13 i = ar n m 13 i)

/-- 2. initBits. -/
def S_initBits : Prop :=
  SpecP c 0 initBitsB [] (fun m => ar n m 13 0 = L ∧ ar n m 16 0 = 0 ∧ ar n m 17 0 = 0)
    (fun _ => K * (n + 1) * (L + 2))
    (fun m m' _ => Same n [10, 16, 17] m m' ∧ BitsOK n m' L)

/-- 4. enum(j), for every prefix `d` of digits below `j`. -/
def S_enum (j : ℕ) (d : ℕ → ℕ) : Prop :=
  SpecP c (nDig kk + 1 - j) (enumB kk) [j]
    (fun m => j ≤ nDig kk ∧ ar n m 13 0 = L ∧ BitsOK n m L ∧ (∀ i < j, d i < base kk L i) ∧
      (∀ i < j, ar n m 15 i = d i) ∧ 0 ≤ ar n m 13 6 ∧ (ar n m 13 6).toNat + blk kk L j ≤ NF)
    (fun _ => K * (n + 1) * (s + 2) * (nDig kk + 1 - j) * blk1 kk L j + K)
    (fun m m' _ => Same n [11, 13, 15] m m' ∧
      ar n m' 13 6 = ar n m 13 6 + blk kk L j ∧ (∀ i, i ≠ 6 → ar n m' 13 i = ar n m 13 i) ∧
      (∀ i < j, ar n m' 15 i = ar n m 15 i) ∧
      (∀ t < blk kk L j, ∀ v < n,
        ar n m' 11 (((ar n m 13 6).toNat + t) * n + v) = colorOf kk (extend kk L d j t) v) ∧
      (∀ idx, (idx < (ar n m 13 6).toNat * n ∨ ((ar n m 13 6).toNat + blk kk L j) * n ≤ idx) →
        ar n m' 11 idx = ar n m 11 idx))

/-- 3. initFam. -/
def S_initFam : Prop :=
  SpecP c (nDig kk + 2) initFamB []
    (fun m => ar n m 13 0 = L ∧ BitsOK n m L ∧ ar n m 13 1 = NF)
    (fun _ => K * (n + 1) * (s + 2) * (nDig kk + 2) * blk1 kk L 0 + 2 * K)
    (fun m m' _ => Same n [11, 13, 15] m m' ∧ (∀ i, i ≠ 6 → ar n m' 13 i = ar n m 13 i) ∧
      FamOK n m' NF (famF kk L))

/-- 5. initAdj. -/
def S_initAdj : Prop :=
  SpecP c 0 initAdjB [] (fun m => InputOK G m) (fun _ => K * (n + 1) * (n + 1))
    (fun m m' _ => Same n [0, 1, 2, 3] m m' ∧ AdjOK G m' Finset.univ)

/-- 6. findRoot. -/
def S_findRoot (A : Finset (Fin n)) : Prop :=
  SpecP c 0 findRootB [] (fun m => AdjOK G m A) (fun _ => K * (n + 1))
    (fun m m' r => m' = m ∧ r = rootVal G A)

/-- 12. deleteRoot(u). -/
def S_delete (A : Finset (Fin n)) (u : Fin n) : Prop :=
  SpecP c 0 deleteB [u.val] (fun m => InputOK G m ∧ AdjOK G m A ∧ u ∈ A) (fun _ => K * (n + 1))
    (fun m m' _ => Same n [0, 1, 2, 3] m m' ∧ AdjOK G m' (A.erase u))

/-- 9. bfs(u). -/
def S_bfs (A : Finset (Fin n)) (u : Fin n) : Prop :=
  SpecP c 0 (bfsB kk) [u.val] (fun m => AdjOK G m A ∧ u ∈ A ∧ ∀ v < n, ar n m 4 v = 0)
    (fun _ => K * (kk + 1) * (n + 1 + Xr G kk A u))
    (fun m m' _ => Same n [4] m m' ∧ BfsOK G m' kk A u)

/-- Facts available during one coloring round. -/
def RoundPre (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (m : ℕ → ℤ) : Prop :=
  InputOK G m ∧ AdjOK G m A ∧ u ∈ A ∧ BfsOK G m kk A u ∧ FamOK n m NF F ∧ (∀ ci v, F ci v < s) ∧
    ar n m 12 0 = u.val

/-- 13. assign(u, ci). -/
def S_assign (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (ci : ℕ) : Prop :=
  SpecP c 0 (assignB kk) [u.val, ci]
    (fun m => RoundPre c G F A u m ∧ ci < NF ∧ CleanCol n m) (fun _ => K * (n + 1))
    (fun m m' _ => Same n [6, 7] m m' ∧ ∀ y : Fin n,
      ar n m' 6 y = layv G kk F ci A u y ∧
      ar n m' 7 y = if layv G kk F ci A u y = s then 1 else 0)

/-- 14. prune. -/
def S_prune (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (ci : ℕ) : Prop :=
  SpecP c 0 (pruneB kk) []
    (fun m => RoundPre c G F A u m ∧ ci < NF ∧ ∀ y : Fin n,
      ar n m 6 y = layv G kk F ci A u y ∧ ar n m 7 y = if layv G kk F ci A u y = s then 1 else 0)
    (fun _ => K * (s + 1) * (n + 1 + Xr G kk A u))
    (fun m m' _ => Same n [7] m m' ∧ ∀ y : Fin n,
      ar n m' 7 y = if surv G kk F ci A u y then 1 else 0)

/-- The out-lists represent the surviving layered graph. -/
def OutListsOK (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (ci : ℕ) (m : ℕ → ℤ) : Prop :=
  ∀ x : Fin n, 0 ≤ ar n m 9 x ∧ (outList n m x).Nodup ∧ (∀ z ∈ outList n m x, 0 ≤ z ∧ z < n) ∧
    ∀ y : Fin n, ((y.val : ℤ) ∈ outList n m x ↔
      surv G kk F ci A u x ∧ y ∈ outSet G kk F ci A u x)

/-- 16. buildOut. -/
def S_buildOut (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (ci : ℕ) : Prop :=
  SpecP c 0 (buildOutB kk) []
    (fun m => RoundPre c G F A u m ∧ ci < NF ∧ (∀ v < n, ar n m 9 v = 0) ∧ ∀ y : Fin n,
      ar n m 6 y = layv G kk F ci A u y ∧ ar n m 7 y = if surv G kk F ci A u y then 1 else 0)
    (fun _ => K * (n + 1 + Xr G kk A u))
    (fun m m' _ => Same n [8, 9] m m' ∧ OutListsOK c G F A u ci m')

/-- Facts available during the depth-first search. -/
def DfsPre (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (ci : ℕ) (m : ℕ → ℤ) : Prop :=
  RoundPre c G F A u m ∧ ci < NF ∧ OutListsOK c G F A u ci m ∧ ∀ y : Fin n,
    ar n m 6 y = layv G kk F ci A u y ∧ ar n m 7 y = if surv G kk F ci A u y then 1 else 0

/-- Cost of a depth-first search below `x`. -/
noncomputable def dfsCost (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (ci : ℕ) (x : Fin n) : ℕ :=
  K * (s + 2) * (ci + kk + 3) * (s + 2 - layv G kk F ci A u x) * (compsFrom G kk F ci A u x).card + K

/-- Room in the output for `extra` more lists. -/
def RoomOK (O : List (List (Fin n))) (extra : ℕ) : Prop :=
  (((O.length + extra : ℕ) : ℤ) * (2 * kk) + 2 * kk + 2) ≤ c.B

/-- 21. emit: append the canonical form of the cycle `path[0..2k)`. -/
def S_emit (O : List (List (Fin n))) (p : List (Fin n)) : Prop :=
  SpecP c 0 (emitB kk) []
    (fun m => OutOK m kk O ∧ RoomOK c O 1 ∧ p.length = 2 * kk ∧ p.Nodup ∧
      ∀ i (h : i < p.length), ar n m 12 i = (p[i]).val)
    (fun _ => K * (kk + 2))
    (fun m m' _ => Same n [13, 14] m m' ∧ (∀ i, i ≠ 2 → ar n m' 13 i = ar n m 13 i) ∧
      OutOK m' kk (O ++ [canonical p]))

/-- 20. complete(ci): `path = u :: q`. -/
def S_complete (F : ℕ → ℕ → ℕ) (ci : ℕ) (O : List (List (Fin n))) (u : Fin n) (q : List (Fin n)) : Prop :=
  SpecP c 1 (completeB kk) [ci]
    (fun m => OutOK m kk O ∧ RoomOK c O (if isFirst F ci q then 1 else 0) ∧ q.length = s ∧ (u :: q).Nodup ∧
      FamOK n m NF F ∧ ci < NF ∧
      ar n m 12 0 = u.val ∧ ∀ i (h : i < q.length), ar n m 12 (i + 1) = (q[i]).val)
    (fun _ => K * (s + 2) * (ci + kk + 2))
    (fun m m' _ => Same n [13, 14] m m' ∧ (∀ i, i ≠ 2 → ar n m' 13 i = ar n m 13 i) ∧
      OutOK m' kk (if isFirst F ci q then O ++ [canonical (u :: q)] else O))

/-- 19. dfs(i, x, ci) after the prefix `pre` (length `i - 1`). -/
def S_dfs (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (ci : ℕ) (O : List (List (Fin n)))
    (pre : List (Fin n)) (x : Fin n) : Prop :=
  SpecP c (s + 3 - pre.length) (dfsB kk) [pre.length + 1, x.val, ci]
    (fun m => DfsPre c G F A u ci m ∧ OutOK m kk O ∧ RoomOK c O (emDfs G kk F ci A u pre x).card ∧
      ar n m 12 0 = u.val ∧
      (∀ i (h : i < pre.length), ar n m 12 (i + 1) = (pre[i]).val) ∧
      layv G kk F ci A u x = pre.length + 1 ∧ surv G kk F ci A u x ∧
      (∀ i (h : i < pre.length), layv G kk F ci A u pre[i] = i + 1) ∧
      List.IsChain (ledge G kk F ci A u) (pre ++ [x]))
    (fun _ => dfsCost c G F A u ci x)
    (fun m m' _ => Same n [12, 13, 14] m m' ∧ (∀ i, i ≠ 2 → ar n m' 13 i = ar n m 13 i) ∧
      (∀ i ≤ pre.length, ar n m' 12 i = ar n m 12 i) ∧
      ∃ O' : List (List (Fin n)), OutOK m' kk (O ++ O') ∧ Multiset.ofList O' = (emDfs G kk F ci A u pre x).val)

/-- 17. runDfs(ci). -/
def S_runDfs (F : ℕ → ℕ → ℕ) (A : Finset (Fin n)) (u : Fin n) (ci : ℕ) (O : List (List (Fin n))) : Prop :=
  SpecP c (s + 4) runDfsB [ci]
    (fun m => DfsPre c G F A u ci m ∧ OutOK m kk O ∧ RoomOK c O (emCol G kk F ci A u).card)
    (fun _ => K * (n + 1) + ∑ x ∈ Finset.univ.filter (fun x : Fin n =>
        layv G kk F ci A u x = 1 ∧ surv G kk F ci A u x), dfsCost c G F A u ci x)
    (fun m m' _ => Same n [12, 13, 14] m m' ∧ (∀ i, i ≠ 2 → ar n m' 13 i = ar n m 13 i) ∧
      ar n m' 12 0 = ar n m 12 0 ∧
      ∃ O' : List (List (Fin n)), OutOK m' kk (O ++ O') ∧ Multiset.ofList O' = (emCol G kk F ci A u).val)

/-- 18. clearColoring. -/
def S_clearCol : Prop :=
  SpecP c 0 clearColB [] (fun _ => True) (fun _ => K * (n + 1))
    (fun m m' _ => Same n [6, 7, 9] m m' ∧ CleanCol n m')

/-- 15. clearBall. -/
def S_clearBall : Prop :=
  SpecP c 0 clearBallB [] (fun _ => True) (fun _ => K * (n + 1))
    (fun m m' _ => Same n [4] m m' ∧ ∀ v < n, ar n m' 4 v = 0)

end ECL


