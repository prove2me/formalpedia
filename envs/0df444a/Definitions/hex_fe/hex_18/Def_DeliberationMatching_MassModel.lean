-- Prove2me | Definitions.hex_fe.hex_18.Def_DeliberationMatching_MassModel
-- name    : DeliberationMatching_MassModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:30:19.768066+00:00
-- url     : https://prove2.me/theorems/fe18efc3-12c9-5e95-b619-c286eb05ee69
-- title:
--   The reparameterization $(X,Y,Z)$, sup-norms, $Z_{\min}$ (Eq. (10)) and the objective $\Phi_R$ in the mass model
-- statement:
--   Three candidates $A,C,B$ (`Cand3`). For a finite set $S$ of voters, $\|X\|_\infty=\max_{v\in S}|X(v)|$ and
--   $$Z_{\min}(v)=\max\Big\{\tfrac{\|X\|_\infty+X(v)}2,\ \tfrac{\|Y\|_\infty-Y(v)}2,\ \tfrac{\|X+Y\|_\infty+X(v)-Y(v)}2\Big\}\quad\text{(Eq. (10))}.$$
--   In the relaxation of Section 5.2 the electorate is a **probability mass** $\rho\ge0$, $\sum_v\rho(v)=1$, on a finite set of voter points; the sup-norms are taken over the support of $\rho$, and
--   $$\Phi_R(X,Y)=\mathbb E X+(R+1)\,\mathbb E Y+R\,\mathbb E[Z_{\min}(X,Y)]$$
--   with expectations under $\rho$ (the left-hand side of Eq. (9) with $Z=Z_{\min}$). Here $X(v)=d(v,C)-d(v,A)$, $Y(v)=d(v,B)-d(v,C)$, $Z(v)=d(v,C)$ (Definition 5.1, Eq. (8)).
--
--   **Formalization Note** The sup-norm is computed in $\mathbb R_{\ge0}$, so it equals the maximum on a nonempty set; on an empty set it would be $0$, which no statement uses (the support of a probability mass is nonempty). After any modification of $X,Y$ the norms, hence $Z_{\min}$, are recomputed.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Definition 5.1 and Eq. (8)–(10), pp. 12–14 (PDF 14–16)

import Mathlib

set_option autoImplicit false

namespace DeliberationMatching

/-- The three candidates `A`, `C`, `B` of Section 5 (Section 5.1 reduces to three candidates;
`C` is the intermediate candidate of the uncovered-set condition). -/
inductive Cand3 : Type
  | A
  | C
  | B
  deriving DecidableEq

instance : Fintype Cand3 :=
  ⟨{Cand3.A, Cand3.C, Cand3.B}, by intro x; cases x <;> simp⟩

/-- The sup-norm `max_{v ∈ S} |X(v)|` of `X` over a finite set `S` of voters (support points),
computed in `ℝ≥0` so that it is the maximum when `S` is nonempty.

arXiv:2511.00986v2, Section 5.2, p. 13 (PDF 15): "by ∥X∥∞, we mean max_v |X(v)|".

**Formalization Note.** On an empty `S` the value is `0`; every statement using it has a
nonempty `S` (the whole electorate, or the support of a probability mass). -/
noncomputable def supNormOn {V : Type} (S : Finset V) (X : V → ℝ) : ℝ :=
  ((S.sup fun v => ‖X v‖₊ : NNReal) : ℝ)

/-- `Z_min(v)` of Eq. (10), with the sup-norms taken over `S`:
`Z_min(v) = max{(∥X∥∞ + X(v))/2, (∥Y∥∞ − Y(v))/2, (∥X + Y∥∞ + X(v) − Y(v))/2}`.

arXiv:2511.00986v2, Lemma 5.2, Eq. (10), p. 13 (PDF 15). -/
noncomputable def zminOn {V : Type} (S : Finset V) (X Y : V → ℝ) (v : V) : ℝ :=
  max (max ((supNormOn S X + X v) / 2) ((supNormOn S Y - Y v) / 2))
    ((supNormOn S (X + Y) + X v - Y v) / 2)

/-- A **probability mass** on a finite set of voter points: `ρ ≥ 0` and `Σ_v ρ(v) = 1`.

arXiv:2511.00986v2, Section 5.2, p. 12 (PDF 14): "we allow the electorate to be represented by a
probability distribution over a finite metric support, normalized to unit mass. … We will
write ρ(v) as the density of a voter at v and normalize Σ_{v∈V} ρ(v) into unit mass." -/
def IsMassDistribution {V : Type} [Fintype V] (ρ : V → ℝ) : Prop :=
  (∀ v, 0 ≤ ρ v) ∧ ∑ v, ρ v = 1

open scoped Classical in
/-- The support `{v | ρ(v) > 0}` of a mass `ρ`. -/
noncomputable def massSupport {V : Type} [Fintype V] (ρ : V → ℝ) : Finset V :=
  Finset.univ.filter (fun v => 0 < ρ v)

/-- `Z_min` in the mass model: Eq. (10) with the sup-norms over the support of `ρ`. -/
noncomputable def zmin {V : Type} [Fintype V] (ρ X Y : V → ℝ) (v : V) : ℝ :=
  zminOn (massSupport ρ) X Y v

/-- The bilinear objective `Φ_R(X, Y) = E X + (R + 1) · E Y + R · E[Z_min(X, Y)]`, with
expectations under the mass `ρ` and `Z_min` recomputed from `X`, `Y` (Eq. (10)).

arXiv:2511.00986v2, Section 5.2, p. 14 (PDF 16): "Φ_R(X, Y) = EX + (R + 1) · EY + R · E[Z_min(X, Y)]";
this is the left-hand side of Eq. (9), p. 13 (PDF 15), with `Z = Z_min`. -/
noncomputable def Phi {V : Type} [Fintype V] (R : ℝ) (ρ X Y : V → ℝ) : ℝ :=
  ∑ v, ρ v * (X v + (R + 1) * Y v + R * zmin ρ X Y v)

end DeliberationMatching


