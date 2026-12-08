-- Prove2me | Definitions.hex_1c.hex_f7.Def_InfoCausalityGW_Boxworld
-- name    : InfoCausalityGW_Boxworld
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:59.557948+00:00
-- url     : https://prove2.me/theorems/1cf7fadc-cefe-5486-898b-a7ae60afdabd
-- title:
--   Boxworld systems: effects, measurements, fine-grained measurements, measurement entropies (11)-(14), (26) and the ghost state (23)-(25)
-- statement:
--   A system is given by a finite table type $T$ and its set of normalized states $\Omega\subseteq\mathbb R^T$; a functional is a table $e$ with $e(\omega)=\sum_te(t)\omega(t)$.
--   1. Effects: $e(\omega)\in[0,1]$ on every state (the maximal boxworld effect space); positive functionals: $e(\omega)\ge0$; a measurement with finite outcome set $K$: effects with $\sum_ke_k(\omega)=1$ on every state; **fine-grained**: every nonzero $e_k$ is indecomposable ($e_k=e'+e''$ with $e',e''$ positive forces $e'\propto e_k$), all compared as functions on states.
--   2. **Measurement entropy** (11): $H_+(\omega)=\inf$ over fine-grained measurements of the Shannon entropy of $(e_k(\omega))_k$.
--   3. For classical $C,M$ and a system $S$ in a classical-system state (subnormalized states $\omega_{c,m}$): $H_+(C\mid M,S)=\inf_{\{f_{k|m}\}}H(C\mid M,K)$ in $p(c,m,k)=f_{k|m}(\omega_{c,m})$ (Eq. (26)); $H_+(B\mid A)=\inf_{\{f_k\}\text{ on }A}\sum_kp(k)H_+(\omega_{B|k})$ (12).
--   4. Elementary boxworld states (families of distributions $p(\cdot|x)$) and $k$-partite boxworld states (normalized behaviours non-signalling across every bipartition); classical-elementary states.
--   5. The ghost state (24)–(25) of $(R,M',\tilde B)$ for a deterministic single-copy protocol and a $B$-side extension $Q_B$: $\omega_{r,m'}=\sum_ap(r)p(m'|r,a)\,q_B(a,\cdot|x_r,\cdot)$; $H_+(R\mid M',\tilde B)$ and $I_+(R\to M',\tilde B)=H(R)-H_+(R\mid M',\tilde B)$ (13); Bob's state of $(R_i,M',B)$ and $H_+(R_i\mid M',B)$.
--
--   **Formalization Note** Outcome sets are $\mathrm{Fin}\,N$ for every $N$ (any finite set up to relabelling). The infima are over nonempty sets bounded below by $0$ when evaluated on states. In (24) $p_A(a|x_r)\,\omega^{a|x_r}_{\tilde B}=q_B(a,\cdot|x_r,\cdot)$ (Eq. (25)).
-- source:
--   arXiv:2610.06604v1, Sec. III A, Eqs. (10)-(14), pp. 4-5; Sec. IV, Eqs. (23)-(26), p. 6; Appendix A, pp. 14-15

import Mathlib
import Definitions.hex_a8.hex_5d.Def_InfoCausalityGW_Info
import Definitions.hex_e8.hex_60.Def_InfoCausalityGW_Behavior
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Definitions.hex_d6.hex_e0.Def_InfoCausalityGW_Protocol

/-!
# Boxworld systems, measurements and measurement entropies

Pompili and Weilenmann, arXiv:2610.06604v1, Sec. III A, Eqs. (11)–(14) (pp. 4–5); Sec. IV,
Eqs. (23)–(26) (p. 6); Appendix A, Lemma A1 and Proposition A3 (pp. 14–15).

A system is described by a finite table type `T` (an entry is a pair (outcomes, inputs)) and its
set of normalized states `Ω ⊆ (T → ℝ)`. An effect is a real linear functional on tables
`e(ω) = ∑_t e t · ω t` with `e(ω) ∈ [0, 1]` on every state; effects are compared as functions on
states. This is the maximal (boxworld) effect space `E^BW`.

* elementary boxworld system with inputs `I`, outputs `O`: tables `O × I → ℝ`, states the
  families of distributions `ω(· | x)`;
* `k`-partite boxworld system (`k` parties of type `(I, O)`): tables
  `(ι → O) × (ι → I) → ℝ`, states the normalized `k`-partite non-signalling behaviours.
-/

namespace InfoCausalityGW

open scoped BigOperators

noncomputable section

open Classical

section General

variable {T : Type} [Fintype T]

/-- Value `e(ω) = ∑_t e t · ω t` of the functional with table `e` on the (sub)state `ω`. -/
def pairing (e ω : T → ℝ) : ℝ := ∑ t, e t * ω t

/-- `e` is an effect on the state space `Ω`: `e(ω) ∈ [0, 1]` for every state. -/
def IsEffect (Ω : Set (T → ℝ)) (e : T → ℝ) : Prop :=
  ∀ ω ∈ Ω, 0 ≤ pairing e ω ∧ pairing e ω ≤ 1

/-- `e` lies in the cone of positive effects: `e(ω) ≥ 0` for every state. -/
def IsPositiveFunctional (Ω : Set (T → ℝ)) (e : T → ℝ) : Prop :=
  ∀ ω ∈ Ω, 0 ≤ pairing e ω

/-- A measurement with finite outcome set `K`: effects `f k` with `∑_k f_k(ω) = 1` on every state. -/
def IsMeasurement (Ω : Set (T → ℝ)) {K : Type} [Fintype K] (f : K → T → ℝ) : Prop :=
  (∀ k, IsEffect Ω (f k)) ∧ ∀ ω ∈ Ω, ∑ k, pairing (f k) ω = 1

/-- `e` is indecomposable: whenever `e = e' + e''` on states with `e', e''` positive, `e'` is
proportional to `e` (and hence so is `e''`). -/
def IsIndecomposable (Ω : Set (T → ℝ)) (e : T → ℝ) : Prop :=
  ∀ e' e'' : T → ℝ, IsPositiveFunctional Ω e' → IsPositiveFunctional Ω e'' →
    (∀ ω ∈ Ω, pairing e ω = pairing e' ω + pairing e'' ω) →
      ∃ t : ℝ, ∀ ω ∈ Ω, pairing e' ω = t * pairing e ω

/-- A fine-grained measurement: a measurement whose nonzero effects are indecomposable. -/
def IsFineGrained (Ω : Set (T → ℝ)) {K : Type} [Fintype K] (f : K → T → ℝ) : Prop :=
  IsMeasurement Ω f ∧ ∀ k, (∃ ω ∈ Ω, pairing (f k) ω ≠ 0) → IsIndecomposable Ω (f k)

/-- Measurement entropy (11): `H+(ω) = inf` over fine-grained measurements (any finite outcome
set) of the Shannon entropy of the outcome distribution `(f_k(ω))_k`. -/
def Hplus (Ω : Set (T → ℝ)) (ω : T → ℝ) : ℝ :=
  sInf {h | ∃ (N : ℕ) (f : Fin N → T → ℝ), IsFineGrained Ω f ∧
    h = FuchsVdGraaf.entropy fun k => pairing (f k) ω}

/-- Conditional measurement entropy of a classical register `C` given a classical register `M`
and a system `S` (Eq. (26), [21, App. A]) in the classical-system state given by the
subnormalized states `ω c m` (total mass `1`): the infimum over families of measurements
`{f_{k|m}}_k` on `S`, one for each value `m` (any finite outcome set), of `H(C | M, K)` in the law
`p(c, m, k) = f_{k|m}(ω_{c,m})`. -/
def HplusCond {C M : Type} [Fintype C] [Fintype M] (Ω : Set (T → ℝ)) (ω : C → M → T → ℝ) : ℝ :=
  sInf {h | ∃ (N : ℕ) (f : M → Fin N → T → ℝ), (∀ m, IsMeasurement Ω (f m)) ∧
    h = condEnt (fun t : C × M × Fin N => pairing (f t.2.1 t.2.2) (ω t.1 t.2.1))
      (fun t => t.1) (fun t => (t.2.1, t.2.2))}

end General

/-- States of an elementary boxworld system with inputs `I` and outputs `O`: tables
`ω (a, x) = p(a | x)` with every `p(· | x)` a probability distribution. -/
def ElemStates (I O : Type) [Fintype I] [Fintype O] : Set (O × I → ℝ) :=
  {ω | (∀ t, 0 ≤ ω t) ∧ ∀ x, ∑ a, ω (a, x) = 1}

/-- States of the `ι`-partite boxworld system whose parties all have inputs `I` and outputs `O`:
normalized behaviours `ω (a, x) = p(a | x)` that are non-signalling across every bipartition (the
marginal of every set `S` of parties is independent of the inputs of the other parties). -/
def MultiStates (ι I O : Type) [Fintype ι] [Fintype I] [Fintype O] :
    Set ((ι → O) × (ι → I) → ℝ) :=
  {ω | (∀ t, 0 ≤ ω t) ∧ (∀ x, ∑ a, ω (a, x) = 1) ∧
    ∀ (S : Finset ι) (x x' : ι → I), (∀ i ∈ S, x i = x' i) → ∀ a₀ : ι → O,
      ∑ a, (if ∀ i ∈ S, a i = a₀ i then ω (a, x) else 0) =
        ∑ a, (if ∀ i ∈ S, a i = a₀ i then ω (a, x') else 0)}

/-- A classical-boxworld state of classical registers `C`, `M` and an elementary boxworld system
with inputs `I`, outputs `O`: subnormalized states `ω c m` (nonnegative tables whose mass
`∑_b ω c m (b, y)` does not depend on `y`) with total mass `∑_{c,m} ∑_b ω c m (b, y) = 1`. -/
def IsClassicalElemState {C M I O : Type} [Fintype C] [Fintype M] [Fintype I] [Fintype O]
    (ω : C → M → O × I → ℝ) : Prop :=
  (∀ c m t, 0 ≤ ω c m t) ∧ (∀ c m y y', ∑ b, ω c m (b, y) = ∑ b, ω c m (b, y')) ∧
  ∀ y, ∑ c, ∑ m, ∑ b, ω c m (b, y) = 1

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

/-- Conditional measurement entropy `H+(B | A)` (12) of the bipartite boxworld state `P`
(a non-signalling behaviour): the infimum over measurements `{f_k}` on the elementary system `A`
of `∑_k p(k) H+(ω_{B|k})`, with `p(k) = f_k(ω_A)` and `ω_{B|k}(b | y) = (f_k ⊗ id)(ω_AB) / p(k)`. -/
def HplusBgivenA (P : Behavior IA IB OA OB) : ℝ :=
  sInf {h | ∃ (N : ℕ) (f : Fin N → OA × IA → ℝ), IsMeasurement (ElemStates IA OA) f ∧
    h = ∑ k, pairing (f k) (fun t => margA P t.1 t.2) *
      Hplus (ElemStates IB OB) (fun u : OB × IB =>
        (∑ t : OA × IA, f k t * P t.1 u.1 t.2 u.2) / pairing (f k) (fun t => margA P t.1 t.2))}

/-! ## The ghost state of Sec. IV -/

variable [Nonempty IA] [Nonempty IB]

/-- The classical-boxworld state (24) of `(R, M', B̃)` after the message, for a deterministic
single-copy protocol `π` on a database of `n + 1` entries and a `B`-side extension `QB` of `P`
(`QB b a y x = q_B(a, b_0, …, b_n | x, y_0, …, y_n)`): for each `(r, m')` the subnormalized state
`∑_a p(r) pA(a | x_r) p(m' | r, a) ω^{a|x_r}_{B̃} = ∑_a p(r) p(m' | r, a) q_B(a, · | x_r, ·)`
of the `(n+1)`-partite boxworld system `B̃` of Bob's ghosts (Eqs. (23)–(25)). -/
def ghostState {n k d' : ℕ} (pR : (Fin (n + 1) → Fin k) → ℝ)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (r : Fin (n + 1) → Fin k) (m' : Fin d') : (Fin (n + 1) → OB) × (Fin (n + 1) → IB) → ℝ :=
  fun t => ∑ a, pR r * π.chan r a m' * QB t.1 a t.2 (π.fX r)

/-- `H+(R | M', B̃)` (26) for the ghost state: infimum over per-message boxworld measurements on
the `(n+1)`-partite system `B̃`. -/
def HplusGhost {n k d' : ℕ} (pR : (Fin (n + 1) → Fin k) → ℝ)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (QB : ExtBehavior n IB IA OB OA) : ℝ :=
  HplusCond (MultiStates (Fin (n + 1)) IB OB) (ghostState pR π QB)

/-- `I+(R → M', B̃) = H(R) − H+(R | M', B̃)` (13), with `H+(R) = H(R)` for the classical `R`. -/
def IplusGhost {n k d' : ℕ} (pR : (Fin (n + 1) → Fin k) → ℝ)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (QB : ExtBehavior n IB IA OB OA) : ℝ :=
  FuchsVdGraaf.entropy pR - HplusGhost pR π QB

/-- The classical-boxworld state of `(R_i, M', B)`, `B` Bob's elementary system:
`ω_{r_i, m'}(b | y) = ∑_{r : r(i) = r_i} ∑_a p(r) p(m' | r, a) p(a, b | x_r, y)`. -/
def bobState {n k d' : ℕ} (P : Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : SingleProtocol n k d' IA IB OA OB) (i : Fin n) (ri : Fin k) (m' : Fin d') :
    OB × IB → ℝ :=
  fun u => ∑ r, if r i = ri then ∑ a, pR r * π.chan r a m' * P a u.1 (π.fX r) u.2 else 0

/-- `H+(R_i | M', B)` for Bob's elementary system `B`. -/
def HplusBob {n k d' : ℕ} (P : Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : SingleProtocol n k d' IA IB OA OB) (i : Fin n) : ℝ :=
  HplusCond (ElemStates IB OB) (bobState P pR π i)

end

end InfoCausalityGW


