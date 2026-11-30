-- Prove2me | Definitions.hex_eb.hex_16.Def_SMFC_Weights
-- name    : SMFC_Weights
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:22:09.083491+00:00
-- url     : https://prove2.me/theorems/eb16a961-ae78-53c6-b568-b9442e635a61
-- title:
--   Weighted packing vocabulary for replicated clutters
-- statement:
--   Vocabulary for replicated clutters (Seymour 1977, pp. 192 and 209), all read off a clutter $\mathbf L$ and a weight map $w:E(\mathbf L)\to\mathbb Z^+$ without constructing the replicated clutter $\mathbf L_w$.
--
--   1. $\mathrm{PacksW}(\mathbf L,w)$: there is $q:\mathbf L\to\mathbb Z^+$ with $\sum_{A\ni x}q(A)\le w(x)$ for all $x\in E(\mathbf L)$ and $\sum_A q(A)=\min_{B\in b(\mathbf L)}\sum_{x\in B}w(x)$, i.e. $\mathbf L_w$ packs. $\mathbf L$ is Mengerian iff $\mathbf L=\{\emptyset\}$ or $\mathrm{PacksW}(\mathbf L,w)$ for all $w$.
--   2. $\tau_w(\mathbf L)=\min_{B\in b(\mathbf L)}\sum_{x\in B}w(x)$ (junk value $0$ if $b(\mathbf L)=\emptyset$).
--   3. $\mathrm{CritW}(\mathbf L,w)$: every $u\in E(\mathbf L)$ with $w(u)>0$ lies in some $B\in b(\mathbf L)$ with $w(B)=\tau_w(\mathbf L)$ (criticality of $\mathbf L_w$).
--   4. $n(\mathbf L)$, the number of points (parallel classes) of $\mathbf L$, and $m(\mathbf L)=\sum_P|P|^2=\sum_{u\in E(\mathbf L)}|\langle u\rangle|$.
--   5. $m_w(\mathbf L)=\sum_{u\in E(\mathbf L)}w(u)\sum_{v\in\langle u\rangle}w(v)$, a lower bound for $m(\mathbf L_w)$.
--   6. $\mathrm{rep}(\mathbf L,x,x')=\mathbf L\cup\{(A-\{x\})\cup\{x'\}:x\in A\in\mathbf L\}$, the replication of $x$ by a new element $x'$.
--
--   These are used to state the minimality conditions (5.2)–(5.8) of Seymour's proof of the main theorem.
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, JCTB 23, https://doi.org/10.1016/0095-8956(77)90031-4, p. 192 (replication, Mengerian) and p. 209 (n(L), m(L))

import Mathlib
import Definitions.hex_56.hex_77.Def_SeymourMFMC_Binary_IsMengerian
import Definitions.hex_5d.hex_b0.Def_SeymourMFMC_Binary_point
import Definitions.hex_0e.hex_bc.Def_SeymourMFMC_Binary_tau

namespace SeymourMFMC.Binary

/-- `PacksW L w`: the replicated clutter `L_w` packs (Seymour 1977, p. 192): there is an integral
packing `q : L → ℤ⁺` with load at most `w x` at every `x ∈ E(L)` whose value equals the minimum
`w`-weight of a member of `b(L)`. This is literally the inner condition of `IsMengerian`. -/
def PacksW {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (w : α → ℕ) : Prop :=
  ∃ q : Finset α → ℕ,
    (∀ x ∈ ground L, ∑ A ∈ L.filter (fun A => x ∈ A), q A ≤ w x) ∧
      ∃ B ∈ blocker L, (∑ A ∈ L, q A = ∑ x ∈ B, w x) ∧
        ∀ B' ∈ blocker L, ∑ x ∈ B, w x ≤ ∑ x ∈ B', w x

/-- `tauW L w = min_{B ∈ b(L)} ∑_{x ∈ B} w x`, the minimum weight of a member of the blocker,
i.e. `τ(L_w)`; junk value `0` when `b(L) = ∅` (that is, `L = {∅}`). -/
def tauW {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (w : α → ℕ) : ℕ :=
  if h : (blocker L).Nonempty then
    ((blocker L).image (fun B => ∑ x ∈ B, w x)).min' (h.image _)
  else 0

/-- `CritW L w`: the replicated clutter `L_w` is critical: every `u ∈ E(L)` of positive weight
lies in a member of `b(L)` of minimum weight. -/
def CritW {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (w : α → ℕ) : Prop :=
  ∀ u ∈ ground L, 0 < w u → ∃ B ∈ blocker L, u ∈ B ∧ ∑ x ∈ B, w x = tauW L w

/-- `npts L = n(L)`, the number of distinct points of `L` (Seymour 1977, p. 209). -/
def npts {α : Type*} [DecidableEq α] (L : Finset (Finset α)) : ℕ :=
  ((ground L).image (point L)).card

/-- `msum L = m(L) = ∑_P |P|^2 = ∑_{u ∈ E(L)} |⟨u⟩|` (Seymour 1977, p. 209). -/
def msum {α : Type*} [DecidableEq α] (L : Finset (Finset α)) : ℕ :=
  ∑ u ∈ ground L, (point L u).card

/-- `mW L w = ∑_{u ∈ E(L)} w(u) · w(⟨u⟩)`, a lower bound for `m(L_w)`. -/
def mW {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (w : α → ℕ) : ℕ :=
  ∑ u ∈ ground L, w u * ∑ v ∈ point L u, w v

/-- `rep L x x'`: replicate the element `x` by a new element `x'` (Seymour 1977, p. 192):
add, for each member `A ∋ x`, the member `(A − {x}) ∪ {x'}`. -/
def rep {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (x x' : α) : Finset (Finset α) :=
  L ∪ (L.filter (fun A => x ∈ A)).image (fun A => insert x' (A.erase x))

end SeymourMFMC.Binary


