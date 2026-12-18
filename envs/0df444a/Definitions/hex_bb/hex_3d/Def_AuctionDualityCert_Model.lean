-- Prove2me | Definitions.hex_bb.hex_3d.Def_AuctionDualityCert_Model
-- name    : AuctionDualityCert_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:36.354482+00:00
-- url     : https://prove2.me/theorems/bb3ddd15-7a5a-5673-8f5d-489098608142
-- title:
--   Value model, DSIC/IR mechanisms and the optimal revenue $\mathrm{Rev}(D)$
-- statement:
--   $n$ bidders and $m$ items with additive valuations. Bidder $i$'s value vector $v_i$ lies in $V_i=[0,v_{\max}]^m$ ($v_{\max}>0$) and is drawn from a distribution $D_i$ with PDF $f_i$ (arbitrary correlation across the bidder's items), independently across bidders; the joint PDF on $V=[0,v_{\max}]^{m\times n}$ is $f(v)=\prod_i f_i(v_i)$. $D$ is *uniform* when every $f_i\equiv v_{\max}^{-m}$ on $V_i$.
--
--   A mechanism $(x,p)$ gives $x_{ij}(v)$, the probability that bidder $i$ receives item $j$, and $p_i(v)$, $i$'s payment. It is *feasible* if $x_{ij}(v)\ge0$ and $\sum_i x_{ij}(v)\le1$; *DSIC* if for every $i$, all $v_i,v_i'\in V_i$ and all $v_{-i}$, $\sum_j x_{ij}(v)v_{ij}-p_i(v)\ge\sum_j x_{ij}(v_i',v_{-i})v_{ij}-p_i(v_i',v_{-i})$; *IR* if $\sum_j x_{ij}(v)v_{ij}-p_i(v)\ge0$ for all $i,v$. Its expected revenue is $\mathrm{Rev}^{(x,p)}(D)=\int_V f(v)\sum_i p_i(v)\,dv$ and $\mathrm{Rev}(D)=\sup_{\text{DSIC, IR, feasible }(x,p)}\mathrm{Rev}^{(x,p)}(D)$.
--
--   **Formalization Note** $x$ and $p$ are measurable and $f\cdot\sum_i p_i$ is integrable on $V$, so the revenue is a genuine integral. $\mathrm{Rev}(D)$ is a real supremum of a nonempty set (the zero mechanism) bounded above by $m\,v_{\max}$ (IR), hence the true supremum. Bidders are `Fin n`, items `Fin m`.
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Section 2, p. 4; Section 3.3, p. 8; Section 4.1, p. 11

import Mathlib

open MeasureTheory

namespace AuctionDualityCert

/-- `V_i = [0, v_max]^m`, the value space of one bidder (arXiv:2606.10112v1, Section 2, p. 4). -/
def valSet (m : ℕ) (vmax : ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ j, 0 ≤ x j ∧ x j ≤ vmax}

/-- `V = [0, v_max]^{m×n}`, the space of value profiles `v = (v_1, …, v_n)`, `v i j = v_ij`
(arXiv:2606.10112v1, Section 2, p. 4). -/
def profileSpace (n m : ℕ) (vmax : ℝ) : Set (Fin n → Fin m → ℝ) :=
  {v | ∀ i, v i ∈ valSet m vmax}

/-- The **value model** of Section 2 (arXiv:2606.10112v1, p. 4): `n` bidders, `m` items, additive
valuations bounded by `v_max > 0`; bidder `i`'s value vector `v_i ∈ V_i = [0, v_max]^m` is drawn from a
continuous distribution `D_i` with PDF `f_i` (arbitrary correlation across one bidder's items),
independently across bidders.

**Formalization Note** `f i` is a nonnegative measurable function whose integral over `V_i` is `1`;
only its values on `V_i` are ever used. Bidders are `Fin n`, items `Fin m`. -/
structure ValueModel (n m : ℕ) where
  /-- the value bound `v_max` -/
  vmax : ℝ
  vmax_pos : 0 < vmax
  /-- the PDF `f_i` of bidder `i`'s value vector -/
  f : Fin n → (Fin m → ℝ) → ℝ
  f_meas : ∀ i, Measurable (f i)
  f_nonneg : ∀ i x, 0 ≤ f i x
  f_total : ∀ i, ∫⁻ x in valSet m vmax, ENNReal.ofReal (f i x) = 1

/-- The joint PDF `f(v) = ∏_i f_i(v_i)` (arXiv:2606.10112v1, Section 2, p. 4). -/
noncomputable def jointDensity {n m : ℕ} (M : ValueModel n m) (v : Fin n → Fin m → ℝ) : ℝ :=
  ∏ i, M.f i (v i)

/-- `D` is the **uniform distribution** on `V` (arXiv:2606.10112v1, Section 3.3, p. 8 and
Section 4.3, p. 13): every `f_i` equals `v_max^{-m}` on `V_i`. -/
def IsUniform {n m : ℕ} (M : ValueModel n m) : Prop :=
  ∀ i, ∀ x ∈ valSet m M.vmax, M.f i x = (M.vmax ^ m)⁻¹

/-- A (direct) **mechanism** `(x, p)` (arXiv:2606.10112v1, Section 2, p. 4): `x v i j = x_ij(v)`, the
probability that bidder `i` receives item `j` at the reported profile `v`, and `p v i = p_i(v)`, the
payment charged to bidder `i`. -/
structure Mechanism (n m : ℕ) where
  x : (Fin n → Fin m → ℝ) → Fin n → Fin m → ℝ
  p : (Fin n → Fin m → ℝ) → Fin n → ℝ

/-- A **feasible allocation rule** (arXiv:2606.10112v1, Section 2, p. 4 and Lemma 11, p. 12): measurable,
with `x_ij(v) ≥ 0` and `∑_i x_ij(v) ≤ 1` for every item `j` and every profile `v ∈ V`. -/
def IsFeasibleAlloc {n m : ℕ} (M : ValueModel n m)
    (x : (Fin n → Fin m → ℝ) → Fin n → Fin m → ℝ) : Prop :=
  (∀ i j, Measurable fun v => x v i j) ∧
    (∀ v ∈ profileSpace n m M.vmax, ∀ i j, 0 ≤ x v i j) ∧
    (∀ v ∈ profileSpace n m M.vmax, ∀ j, ∑ i, x v i j ≤ 1)

/-- A **DSIC, IR, feasible mechanism** (arXiv:2606.10112v1, Section 2, p. 4; Section 4.1, p. 11):
the allocation rule is feasible; DSIC: for every bidder `i`, all `v_i, v_i' ∈ V_i` and all `v_{-i}`,
`∑_j x_ij(v)·v_ij − p_i(v) ≥ ∑_j x_ij(v_i', v_{-i})·v_ij − p_i(v_i', v_{-i})`; IR: for all bidders `i`
and all profiles `v ∈ V`, `∑_j x_ij(v)·v_ij − p_i(v) ≥ 0`.

**Formalization Note** Payments are measurable and `f(v)·∑_i p_i(v)` is integrable on `V`, so that
the expected revenue `Rev^{(x,p)}(D) = ∫_V f(v) ∑_i p_i(v) dv` is a genuine integral. `(v_i', v_{-i})`
is `Function.update v i v_i'`. -/
def IsAdmissible {n m : ℕ} (M : ValueModel n m) (A : Mechanism n m) : Prop :=
  IsFeasibleAlloc M A.x ∧ (∀ i, Measurable fun v => A.p v i) ∧
    (∀ v ∈ profileSpace n m M.vmax, ∀ i, ∀ u ∈ valSet m M.vmax,
      ∑ j, A.x (Function.update v i u) i j * v i j - A.p (Function.update v i u) i ≤
        ∑ j, A.x v i j * v i j - A.p v i) ∧
    (∀ v ∈ profileSpace n m M.vmax, ∀ i, 0 ≤ ∑ j, A.x v i j * v i j - A.p v i) ∧
    IntegrableOn (fun v => jointDensity M v * ∑ i, A.p v i) (profileSpace n m M.vmax)

/-- The expected revenue `Rev^{(x,p)}(D) = ∫_V f(v) (∑_i p_i(v)) dv` (arXiv:2606.10112v1, Section 4.1,
p. 11). -/
noncomputable def revenue {n m : ℕ} (M : ValueModel n m) (A : Mechanism n m) : ℝ :=
  ∫ v in profileSpace n m M.vmax, jointDensity M v * ∑ i, A.p v i

/-- The optimal revenue `Rev(D) = sup_{DSIC, IR, feasible (x,p)} Rev^{(x,p)}(D)`
(arXiv:2606.10112v1, Section 2, p. 4; Section 4.1, p. 11).

**Formalization Note** A real supremum: the set is nonempty (the zero mechanism) and bounded above by
`m·v_max` (IR and `∫_V f = 1`), so `sSup` is the true supremum. -/
noncomputable def contRev {n m : ℕ} (M : ValueModel n m) : ℝ :=
  sSup {r | ∃ A : Mechanism n m, IsAdmissible M A ∧ revenue M A = r}

end AuctionDualityCert


