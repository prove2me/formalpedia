-- Prove2me | Definitions.hex_90.hex_e1.Def_perishable_inventory_dynamics
-- name    : perishable_inventory_dynamics
-- status  : Definition
-- author  : @Ming Hu
-- created : 2026-11-25T01:03:22.242889+00:00
-- url     : https://prove2.me/theorems/90e1ad81-0c51-45f0-aca7-c3ed290c708a
-- title:
--   FIFO perishable inventory with lost sales: sample-path dynamics, window packing and the switching rule
-- statement:
--   This file fixes the sample-path dynamics of the perishable inventory model of Section 3 of the source paper, on one demand sequence, together with the window packing of eq. (1) and the switching rule of Definition 1 in an earlier version of the paper, which only a retired item uses.
--
--   A single item is reviewed in periods $t=0,1,2,\dots$ (period $t$ here is period $t+1$ of the paper). Each unit can be sold in $m\ge1$ consecutive periods including its arrival period. Stock is recorded by remaining life: for $k<m$, bucket $k$ holds the units that can still be sold in the current period and in the next $k$ periods, so bucket $0$ holds the units in their last selling period and a new order enters bucket $m-1$. The store starts empty.
--
--   1. **Ordering.** With pre-order stock $x_t$ and total usable stock $I_t=\sum_{k<m}x_t(k)$, a target $y_t$ makes the store order $(y_t-I_t)^+$, which arrives immediately in bucket $m-1$. Stock after ordering is $Y_t=\max\{I_t,y_t\}$.
--   2. **Selling oldest first.** Demand $d_t\ge0$ is served from bucket $0$ upward, and unmet demand is lost: from the post-order stock $v$, bucket $k$ keeps $\min\{v(k),\,(v(0)+\cdots+v(k)-d_t)^+\}$ units.
--   3. **Expiry and aging.** The units left in bucket $0$ expire; their number is $E_t$. The units left in bucket $k+1$ form bucket $k$ of the next period, and bucket $m-1$ starts empty.
--   4. **Cost.** The realized cost of period $t$ is
--   $$c_t=h\,(Y_t-d_t)^++p\,(d_t-Y_t)^++w\,E_t,$$
--   so every unit left after demand pays holding cost $h$, including an expiring one, every lost unit pays $p$, and every expiring unit pays an extra $w$.
--   5. **Disjoint lifetime windows.** The window that starts in period $i$ covers periods $i,\dots,i+m-1$ and has surplus $y_i-(d_i+\cdots+d_{i+m-1})$. For $n\ge0$,
--   $$P_n(y)=\max_{J\in\mathcal J_n}\sum_{i\in J}\bigl(y_i-(d_i+\cdots+d_{i+m-1})\bigr),$$
--   where $\mathcal J_n$ is the family of sets of starting periods of pairwise disjoint windows inside periods $0,\dots,n-1$, the empty set included.
--   6. **Switching rule (Definition 1 in an earlier version of the paper).** Fix an incumbent target $s$, a reduction $\Delta$ and an on/off trial signal for each period. The balance starts at $p\Delta$. In a period whose signal is on, the rule computes the actual cut $c=s-\max\{I_t,s-\Delta\}$ and uses target $s-\Delta$ if $c>0$ and the balance is at least $pc$. After such a reduction it adds $hc$ to the balance if stock remains after demand and subtracts $pc$ if demand takes all the stock. In every other period it uses target $s$ and leaves the balance unchanged.
--
--   These definitions are shared by every statement of the mission that involves the dynamics.
--
--   **Formalization Note** Stock vectors are functions $\mathbb N\to\mathbb R$; buckets $k\ge m$ are never used. The Lean names are `leftover` (stock left in a bucket after demand), `postOrder`, `ageStock`, `preInv` and `postInv` (pre- and post-order stock in period $t$ under targets $y$), `stockAfterOrder` ($Y_t$), `expiry` ($E_t$), `periodCost` ($c_t$), `windowSurplus`, `windowCollections` ($\mathcal J_n$), `packing` ($P_n$, a supremum over a finite nonempty set), `trialCut`, `switchState` (stock and balance of the switching rule) and `switchTarget` (its target in period $t$). That version's seven-day leftover signal is replaced by an arbitrary Boolean sequence, which contains it as a special case.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 3 (model), pp. 6-8, and eq. (1), p. 8; the switching rule is from an earlier version of the paper.

import Mathlib

namespace PerishableInventory

/-! # FIFO dynamics of a fixed-lifetime perishable inventory on one demand path

Source: M. Hu (2026), "A 1.582 Guarantee for Base-Stock Policies in Perishable Inventory Systems
with Lost Sales", Section 3 (model), eq. (1), and Definition 1.

Periods are indexed `t = 0, 1, 2, …`; period `t` here is period `t + 1` of the paper. Each unit
can be sold in `m` consecutive periods including its arrival period. Stock is recorded by
remaining life: for `k < m`, bucket `k` holds the units that can still be sold in the current
period and in the next `k` periods. Bucket `0` holds the units in their last selling period, and
a fresh order enters bucket `m - 1`. Buckets `k ≥ m` are never used. -/

/-- Units left in bucket `k` after demand `d` is served oldest first from the stock vector `v`:
`min (v k) ((v 0 + ⋯ + v k) - d)⁺`. Demand beyond the total stock is lost. -/
noncomputable def leftover (v : ℕ → ℝ) (d : ℝ) (k : ℕ) : ℝ :=
  min (v k) (max 0 ((∑ j ∈ Finset.range (k + 1), v j) - d))

/-- Post-order stock: with pre-order stock `x` and target `r`, the store orders
`max 0 (r - I)`, where `I = x 0 + ⋯ + x (m - 1)` is its total usable stock. The order arrives
immediately and enters bucket `m - 1`. -/
noncomputable def postOrder (m : ℕ) (x : ℕ → ℝ) (r : ℝ) : ℕ → ℝ :=
  fun k => if k = m - 1 then x k + max 0 (r - ∑ j ∈ Finset.range m, x j) else x k

/-- Next period's pre-order stock: after demand `d` is served from `v`, the units left in
bucket `k + 1` move to bucket `k`, the units left in bucket `0` expire, and bucket `m - 1`
starts empty. -/
noncomputable def ageStock (m : ℕ) (v : ℕ → ℝ) (d : ℝ) : ℕ → ℝ :=
  fun k => if k + 1 < m then leftover v d (k + 1) else 0

/-- Pre-order stock by remaining life at the start of period `t`, starting from an empty store,
when the store follows the targets `y` on the demand path `d`. -/
noncomputable def preInv (m : ℕ) (d y : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | t + 1 => ageStock m (postOrder m (preInv m d y t) (y t)) (d t)

/-- Post-order stock by remaining life in period `t`. -/
noncomputable def postInv (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : ℕ → ℝ :=
  postOrder m (preInv m d y t) (y t)

/-- Total stock after ordering in period `t` (the paper's `Y_t`). -/
noncomputable def stockAfterOrder (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, postInv m d y t k

/-- Units that expire at the end of period `t` (the paper's `E_t`): the units of bucket `0`
that are left after demand. -/
noncomputable def expiry (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : ℝ :=
  leftover (postInv m d y t) (d t) 0

/-- Realized cost of period `t` (the paper's `c_t`): holding cost `h` on every unit left after
demand (including units that expire), lost-sales penalty `p` per unit of unmet demand, and
expiry charge `w` per expiring unit. -/
noncomputable def periodCost (m : ℕ) (h p w : ℝ) (d y : ℕ → ℝ) (t : ℕ) : ℝ :=
  h * max 0 (stockAfterOrder m d y t - d t) + p * max 0 (d t - stockAfterOrder m d y t)
    + w * expiry m d y t

/-! ## Disjoint lifetime windows (eq. (1) of the paper) -/

/-- Surplus of the lifetime window that starts in period `i`:
`y i - (d i + d (i + 1) + ⋯ + d (i + m - 1))`. -/
noncomputable def windowSurplus (m : ℕ) (d y : ℕ → ℝ) (i : ℕ) : ℝ :=
  y i - ∑ j ∈ Finset.range m, d (i + j)

/-- Sets `J` of starting periods of pairwise disjoint complete `m`-period windows inside the
periods `0, …, n - 1` (the empty set included). -/
def windowCollections (m n : ℕ) : Set (Finset ℕ) :=
  {J | (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j}

/-- `P_n(y)`: the largest total surplus over collections of disjoint complete lifetime windows
in the first `n` periods. -/
noncomputable def packing (m n : ℕ) (d y : ℕ → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}

/-! ## The switching rule of Definition 1, with an arbitrary trial signal -/

/-- Actual stock reduction `s - max I (s - Δ)` from using target `s - Δ` instead of `s` when the
pre-order stock is `x`, with total `I = x 0 + ⋯ + x (m - 1)`. -/
noncomputable def trialCut (m : ℕ) (s Δ : ℝ) (x : ℕ → ℝ) : ℝ :=
  s - max (∑ j ∈ Finset.range m, x j) (s - Δ)

/-- State of the switching rule at the start of period `t`, starting from an empty store:
pre-order stock by remaining life and the balance, which starts at `p * Δ`. In period `t`, with
cut `c = trialCut m s Δ x`, the rule uses target `s - Δ` exactly when `signal t` is on, `c > 0`,
and the balance is at least `p * c`. After such a reduction it adds `h * c` to the balance if
stock remains after demand and subtracts `p * c` if demand takes all the stock. In every other
period it uses target `s` and leaves the balance unchanged. -/
noncomputable def switchState (m : ℕ) (h p s Δ : ℝ) (signal : ℕ → Bool) (d : ℕ → ℝ) :
    ℕ → (ℕ → ℝ) × ℝ
  | 0 => (fun _ => 0, p * Δ)
  | t + 1 =>
    let x := (switchState m h p s Δ signal d t).1
    let β := (switchState m h p s Δ signal d t).2
    let c := trialCut m s Δ x
    if signal t = true ∧ 0 < c ∧ p * c ≤ β then
      (ageStock m (postOrder m x (s - Δ)) (d t),
        if d t < ∑ k ∈ Finset.range m, postOrder m x (s - Δ) k then β + h * c else β - p * c)
    else (ageStock m (postOrder m x s) (d t), β)

/-- Target used by the switching rule in period `t`: `s - Δ` in a period where the rule lowers
the target, and `s` otherwise. -/
noncomputable def switchTarget (m : ℕ) (h p s Δ : ℝ) (signal : ℕ → Bool) (d : ℕ → ℝ)
    (t : ℕ) : ℝ :=
  if signal t = true ∧ 0 < trialCut m s Δ (switchState m h p s Δ signal d t).1 ∧
      p * trialCut m s Δ (switchState m h p s Δ signal d t).1 ≤
        (switchState m h p s Δ signal d t).2
  then s - Δ else s

end PerishableInventory


