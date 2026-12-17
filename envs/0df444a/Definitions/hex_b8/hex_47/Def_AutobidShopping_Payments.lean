-- Prove2me | Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
-- name    : AutobidShopping_Payments
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:04:23.276112+00:00
-- url     : https://prove2.me/theorems/b8478766-2b31-5dc3-a058-4d7be3d36c5d
-- title:
--   GSP without self-pricing, VCG payments and revenue
-- statement:
--   Payment rules of Sections 2.1–2.2 (pp. 6–7) for bids $b$ and a ranking $a$.
--
--   1. **GSP** (no self-pricing). For the item $(i,j)=a(k)$ with $k\le K$, the per-click price is $\tau^{GSP}_{ij}(a,b)=\max\{b_{i'j'} : (i',j')=a(k'),\ k'>k,\ i'\ne i\}$, the highest bid among *all* lower-ranked items of other bidders ($\max\emptyset=0$); the item pays $c_k\tau^{GSP}_{ij}$, and an item ranked beyond $K$ pays $0$. $P^{GSP}_i(a,b)=\sum_j p^{GSP}_{ij}(a,b)$.
--   2. **VCG.** Bid-welfare $W(a,b)=\sum_{k\le K}c_k b_{a(k)}$; $b_{-i}$ sets all of bidder $i$'s bids to $0$; $W^{opt}_{-i}(b)=\max_{a'\in\Omega}W(a',b_{-i})$; $W_{-i}(a,b)=\sum_{k\le K}\mathbf 1[a(k)\notin\{i\}\times[m]]\,c_k b_{a(k)}$; $P^{VCG}_i(a,b)=W^{opt}_{-i}(b)-W_{-i}(a,b)$.
--   3. **Mechanism and revenue.** $M\in\{GSP,VCG\}$ selects $P^M_i$; $\mathrm{Rev}^M(a,b)=\sum_i P^M_i(a,b)$.
--
--   **Formalization Note** Both rules are defined for every ranking; the paper and every statement of this mission evaluate them at valid rankings only. Ranks are 0-based and an item at a rank $\ge K$ has click-through rate $0$, so it pays $0$ under GSP and contributes $0$ to $W$ and $W_{-i}$.
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Sections 2.1–2.2, pp. 6–7, and p. 13

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model

namespace AutobidShopping

/-!
# GSP (without self-pricing) and VCG payments, and revenue

Dütting, Li, Paes Leme, Spendlove and Teng, *Autobidding Equilibria in Sponsored Shopping*,
arXiv:2602.21966v2, Section 2.1 (GSP, p. 6), Section 2.2 (VCG, p. 7), and `Rev^M` (p. 13).

**Formalization Note.**
* Ranks are 0-based (`t : Fin (n * m)`); `ctr c t` is the click-through rate of rank `t`
  (`0` beyond the `K` slots), see `Definitions.Def_AutobidShopping_Model`.
* GSP (p. 6): the per-click price of the item at rank `t` is
  `τ = max {b_{a(s)} | s > t, a(s) is not owned by the owner of a(t)}`, the maximum over **all**
  lower-ranked items of other bidders, with `max ∅ = 0`. Its payment is `c_t · τ`; an item ranked
  beyond the `K` slots pays `0` (its click-through rate is `0`). Bidder `i` pays the sum over its
  items.
* VCG (p. 7): `W(a, b) = Σ_{k ≤ K} c_k b_{a(k)}`; `b_{−i}` replaces all of bidder `i`'s bids by
  `0` (the items stay in `Ω`); `W^opt_{−i}(b) = max_{a' ∈ Ω} W(a', b_{−i})`;
  `W_{−i}(a, b) = Σ_{k ≤ K} 1[a(k) ∉ {i} × [m]] c_k b_{a(k)}`;
  `P^VCG_i(a, b) = W^opt_{−i}(b) − W_{−i}(a, b)` (a bidder-level payment).
* Both payment rules are defined for every ranking `a` and every bid profile `b`; the paper only
  evaluates them at valid `a`, and every statement of the mission does the same.
* `revenue M c b a = Rev^M(a, b) = Σ_i P^M_i(a, b)` (p. 13).
-/

open Finset

/-- GSP per-click price of the item at 0-based rank `t` (p. 6): the highest bid among all
lower-ranked items owned by other bidders, `0` if there is none. -/
noncomputable def gspPrice {n m : ℕ} (b : Item n m → ℝ) (a : Alloc n m) (t : Fin (n * m)) : ℝ :=
  if h : (univ.filter fun s : Fin (n * m) => t < s ∧ (a s).1 ≠ (a t).1).Nonempty then
    (univ.filter fun s : Fin (n * m) => t < s ∧ (a s).1 ≠ (a t).1).sup' h fun s => b (a s)
  else 0

/-- GSP payment of bidder `i`: `P^GSP_i(a, b) = Σ_j p^GSP_ij(a, b)` with
`p^GSP_ij = c_k τ^GSP_ij` for the item at rank `k ≤ K` and `0` beyond the slots (p. 6). -/
noncomputable def gspPayment {n m K : ℕ} (c : Fin K → ℝ) (b : Item n m → ℝ) (a : Alloc n m)
    (i : Fin n) : ℝ :=
  ∑ t : Fin (n * m), if (a t).1 = i then ctr c t * gspPrice b a t else 0

/-- Bid-welfare `W(a, b) = Σ_{k=1}^K c_k b_{a(k)}` (p. 7). -/
def bidWelfare {n m K : ℕ} (c : Fin K → ℝ) (b : Item n m → ℝ) (a : Alloc n m) : ℝ :=
  ∑ t : Fin (n * m), ctr c t * b (a t)

/-- `b_{−i}`: all bids of bidder `i` replaced by zero (p. 7). -/
def removeBidder {n m : ℕ} (b : Item n m → ℝ) (i : Fin n) : Item n m → ℝ :=
  fun x => if x.1 = i then 0 else b x

/-- `W^opt_{−i}(b) = max_{a' ∈ Ω} W(a', b_{−i})` (p. 7). -/
noncomputable def optBidWelfareWithout {n m K : ℕ} (c : Fin K → ℝ) (b : Item n m → ℝ)
    (i : Fin n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a' : Alloc n m => bidWelfare c (removeBidder b i) a'

/-- `W_{−i}(a, b) = Σ_{k=1}^K 1[a(k) ∉ {i} × [m]] c_k b_{a(k)}` (p. 7). -/
def othersBidWelfare {n m K : ℕ} (c : Fin K → ℝ) (b : Item n m → ℝ) (a : Alloc n m)
    (i : Fin n) : ℝ :=
  ∑ t : Fin (n * m), if (a t).1 ≠ i then ctr c t * b (a t) else 0

/-- VCG payment `P^VCG_i(a, b) = W^opt_{−i}(b) − W_{−i}(a, b)` (p. 7). -/
noncomputable def vcgPayment {n m K : ℕ} (c : Fin K → ℝ) (b : Item n m → ℝ) (a : Alloc n m)
    (i : Fin n) : ℝ :=
  optBidWelfareWithout c b i - othersBidWelfare c b a i

/-- The payment rule `M ∈ {GSP, VCG}`. -/
inductive Mechanism
  | GSP
  | VCG
  deriving DecidableEq

/-- `P^M_i(a, b)` for `M ∈ {GSP, VCG}`. -/
noncomputable def payment {n m K : ℕ} : Mechanism → (Fin K → ℝ) → (Item n m → ℝ) → Alloc n m →
    Fin n → ℝ
  | .GSP => gspPayment
  | .VCG => vcgPayment

/-- Revenue `Rev^M(a, b) = Σ_i P^M_i(a, b)` (p. 13). -/
noncomputable def revenue {n m K : ℕ} (M : Mechanism) (c : Fin K → ℝ) (b : Item n m → ℝ)
    (a : Alloc n m) : ℝ :=
  ∑ i, payment M c b a i

end AutobidShopping


