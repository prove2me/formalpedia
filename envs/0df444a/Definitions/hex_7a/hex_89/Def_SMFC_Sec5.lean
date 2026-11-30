-- Prove2me | Definitions.hex_7a.hex_89.Def_SMFC_Sec5
-- name    : SMFC_Sec5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:45:09.692405+00:00
-- url     : https://prove2.me/theorems/7a89b40b-d815-5c3d-b768-5a6ef81369c4
-- title:
--   Section 5 objects: Z, Z_i, U_i, U_i*, the relation =>
-- statement:
--   The objects of Seymour 1977, Section 5, pp. 210–214, for a critical binary clutter $\mathbf L$:
--
--   1. $Z=\{z\in E(\mathbf L):$ for each $x\in E(\mathbf L)$, if $x\to z$ then $z\to x\}$;
--   2. for $z\in Z$, the class $Z_i=\langle z\rangle\cup\{y:y\to z\}$ of the partition of $Z$ into unions of two points; the set of classes $\{Z_1,\dots,Z_p\}$;
--   3. $U_i=\{x\in E(\mathbf L)-Z:\{z\in Z:z\to x\}=Z_i\}$;
--   4. $U_i^*$, the initial elements of $\mathbf L_i=\mathbf L/Z_i$ contained in $U_i$;
--   5. the relation $u\Rightarrow v$ (for $u\in U_i^*$): there is no $B\in mb(\mathbf L)$ with $u\in B$, $v\notin B$ and $B\cap Z_i=\emptyset$.
--
--   Decidability instances for the relations $x\to y$ and "initial" are included.
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, JCTB 23, https://doi.org/10.1016/0095-8956(77)90031-4, pp. 210-214

import Mathlib
import Definitions.hex_95.hex_08.Def_SMFC_MinCE
import Definitions.hex_6a.hex_f4.Def_SeymourMFMC_Binary_Arrow
import Definitions.hex_c2.hex_a5.Def_SeymourMFMC_Binary_IsInitial
import Definitions.hex_79.hex_41.Def_SeymourMFMC_Binary_contraction

namespace SeymourMFMC.Binary

instance instDecidableArrow {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (x y : α) :
    Decidable (Arrow L x y) := by
  unfold Arrow; infer_instance

instance instDecidableIsInitial {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (y : α) :
    Decidable (IsInitial L y) := by
  unfold IsInitial; infer_instance

/-- `Zset L = Z = {z ∈ E(L) : for each x ∈ E(L), if x → z then z → x}` (Seymour 1977, p. 210). -/
def Zset {α : Type*} [DecidableEq α] (L : Finset (Finset α)) : Finset α :=
  (ground L).filter (fun z => ∀ x ∈ ground L, Arrow L x z → Arrow L z x)

/-- `Zblock L z = ⟨z⟩ ∪ {y : y → z}`: for `z ∈ Z` this is the class `Zᵢ` containing `z` of the
partition of `Z` into unions of two points (Seymour 1977, p. 212, after (5.14)). -/
def Zblock {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (z : α) : Finset α :=
  point L z ∪ (ground L).filter (fun y => Arrow L y z)

/-- `Zblocks L = {Z₁, …, Z_p}`, the classes of the partition of `Z` (Seymour 1977, p. 212). -/
def Zblocks {α : Type*} [DecidableEq α] (L : Finset (Finset α)) : Finset (Finset α) :=
  (Zset L).image (Zblock L)

/-- `Ublock L Zi = Uᵢ = {x ∈ E(L) − Z : {z ∈ Z : z → x} = Zᵢ}` (Seymour 1977, p. 213). -/
def Ublock {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (Zi : Finset α) : Finset α :=
  (ground L \ Zset L).filter (fun x => (Zset L).filter (fun z => Arrow L z x) = Zi)

/-- `Ustar L Zi = Uᵢ*`, the initial elements of `Lᵢ = L/Zᵢ` contained in `Uᵢ`
(Seymour 1977, p. 214). -/
def Ustar {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (Zi : Finset α) : Finset α :=
  (Ublock L Zi).filter (fun x => IsInitial (contraction L Zi) x)

/-- `Imp L Zi u v` is the relation `u ⇒ v` of Seymour 1977, p. 214 (for `u ∈ Uᵢ*`, `v ∈ Uⱼ*`,
`i ≠ j`): there is no `B ∈ mb(L)` with `u ∈ B`, `v ∉ B` and `B ∩ Zᵢ = ∅`. -/
def Imp {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (Zi : Finset α) (u v : α) : Prop :=
  ¬ ∃ B ∈ mb L, u ∈ B ∧ v ∉ B ∧ Disjoint B Zi

end SeymourMFMC.Binary


