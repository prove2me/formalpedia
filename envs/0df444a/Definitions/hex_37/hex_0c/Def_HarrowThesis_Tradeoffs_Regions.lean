-- Prove2me | Definitions.hex_37.hex_0c.Def_HarrowThesis_Tradeoffs_Regions
-- name    : HarrowThesis_Tradeoffs_Regions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T15:33:51.43516+00:00
-- url     : https://prove2.me/theorems/370c7adc-b2bd-5e1e-8e68-5be237a2fa5d
-- title:
--   Capacity regions $C_{\rm NSD}$, $C_{\rm M}$, $C_{\rm NTP}$, $C_{\rm ED}$ of a bipartite state (Eqs. (4.5), (4.7), (4.12), (4.18)) and their regularized one-shot formulas
-- statement:
--   - Rates: for a resource $\alpha$ and $z>0$, $z\alpha$ is Definition 1.20; a rate-$0$ term is the null resource (absent). $\langle\rho^{AB}\rangle$ is the static i.i.d. resource $(\rho^{\otimes n})_n$ (Definition 1.18).
--   - **Operational regions** (Definition 1.16 resource inequalities):
--     $C_{\rm NSD}(\rho)$ = all $(Q,R)$ with $Q,R\ge0$ and $\langle\rho^{AB}\rangle+Q[q\to q]\ge R[c\to c]$ (4.5);
--     $C_{\rm M}(\rho)$ = all $(Q,E)$ with $Q,E\ge0$ and $\langle\rho^{AB}\rangle+Q[q\to q]\ge E[q\,q]$ (4.7);
--     $C_{\rm NTP}(\rho)$ = all $(R,Q)$ with $R,Q\ge0$ and $\langle\rho^{AB}\rangle+R[c\to c]\ge Q[q\to q]$ (4.12);
--     $C_{\rm ED}(\rho)$ = all $(R,E)$ with $R,E\ge0$ and $\langle\rho^{AB}\rangle+R[c\to c]\ge E[q\,q]$ (4.18).
--   - **Regularization**: for one-shot regions $C(l)$, $\overline{\bigcup_{l\ge1}\frac1lC(l)}$ (closure in $\mathbb R^2$ of the union of the scaled sets).
--   - **One-shot regions**, each "max" being a supremum in the extended reals over ensembles with every finite label set $\{1,\dots,m\}$, Alice output $A'$ of every finite dimension $k$, $E'$ of every finite dimension $k'$, and every purification $|\psi\rangle^{ABE}\supseteq\rho^{AB}$ with $E$ of every finite dimension:
--     $\widetilde C^{(1)}_{\rm NSD}(\rho)$: $R\ge0$, $Q\ge0$, $R\le Q+\sup\{I(A'\rangle BX)_\sigma:H(A'|X)_\sigma\le Q\}$, $\sigma$ as in (4.6) for an ensemble of operations;
--     $\widetilde C^{(1)}_{\rm M}(\rho)$: $Q\ge0$, $E\ge0$, $E\le Q+\sup\{I(A'\rangle BX)_\sigma:\tfrac12I(A';EE'|X)_\sigma\le Q\}$, $\sigma$ as in (4.9) for an ensemble of isometries $A\to A'E'$;
--     $\widetilde C^{(1)}_{\rm NTP}(\rho)$: $R\ge0$, $Q\ge0$, $Q\le\sup\{I(A'\rangle BX)_\sigma:I(A';B|X)_\sigma+I(X;BE)_\sigma\le R\}$, $\sigma=\mathbb T(\psi)$ as in (4.14) for an instrument $A\to A'X$;
--     $\widetilde C^{(1)}_{\rm ED}(\rho)$: $R\ge0$, $E\ge0$, $E\le\sup\{I(A'\rangle BX)_\sigma:I(A';EE'|X)_\sigma+I(X;BE)_\sigma\le R\}$, $\sigma=\mathbb T'(\psi)$ as in (4.20) for an instrument $A\to A'E'X$ with pure quantum output.
--   - $\widetilde C_{\rm NSD}(\rho)$, $\widetilde C_{\rm M}(\rho)$, $\widetilde C_{\rm NTP}(\rho)$, $\widetilde C_{\rm ED}(\rho)$ are the regularizations of $l\mapsto\widetilde C^{(1)}((\rho^{AB})^{\otimes l})$.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, §§4.2.2–4.2.5, Eqs. (4.5), (4.7), (4.12), (4.18) and the regions of Theorems 4.6–4.9, pp. 105–109

import Mathlib
import Definitions.hex_13.hex_e4.Def_HarrowThesis_Tradeoffs_States
import Definitions.hex_e5.hex_f7.Def_HarrowThesis_Tradeoffs_UnitRes

/-!
# Capacity regions of a bipartite state and their regularized formulas (Harrow, §4.2)

Harrow, arXiv:quant-ph/0512255v1, §§4.2.2–4.2.5, pp. 105–109: the operational regions
`C_NSD`, `C_M`, `C_NTP`, `C_ED` defined by the resource inequalities (4.5), (4.7), (4.12), (4.18)
(Definition 1.16), the one-shot regions `C̃^{(1)}` of Theorems 4.6–4.9 and their regularized
closures `C̃ = closure(⋃_{l ≥ 1} (1/l) C̃^{(1)}(ρ^{⊗l}))`.

The book's `max_σ` is a supremum over ensembles with finite but unbounded label sets and
dimensions (label set `Fin m`, Alice's output `A′ = Fin k`, `E′ = Fin k′`, purifying environment
`E = Fin e`, every `m, k, k′, e`); it is taken in `EReal` (the supremum of the empty family is
`⊥`; the families below are never empty for `Q ≥ 0` or `R ≥ 0`).
-/

open scoped Matrix ComplexOrder MatrixMap Pointwise

namespace HarrowThesis.Tradeoffs

/-- A resource at a nonnegative rate, `z α` (Definition 1.20 for `z > 0`), with the convention
that a rate-`0` term is absent: `0 α` is the null resource. -/
noncomputable def rate (z : ℝ) (α : AsymRes) : AsymRes :=
  if 0 < z then z • α else AsymRes.zero

/-- The static i.i.d. resource `⟨ρ^{AB}⟩ = (ρ^{⊗n})_n` of a bipartite state (Definition 1.18). -/
noncomputable def staticIID {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : AsymRes :=
  AsymRes.iid (staticRes ρ)

section Operational

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The **noisy super-dense coding capacity region** `C_NSD(ρ^{AB})` (p. 105): the pairs `(Q, R)`
with `Q ≥ 0`, `R ≥ 0` and `⟨ρ^{AB}⟩ + Q [q → q] ≥ R [c → c]` (4.5). -/
noncomputable def capNSD (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (staticIID ρ + rate q.1 qubit).Ge (rate q.2 cbit)}

/-- The **mother capacity region** `C_M(ρ^{AB})` (p. 106): the pairs `(Q, E)` with `Q ≥ 0`,
`E ≥ 0` and `⟨ρ^{AB}⟩ + Q [q → q] ≥ E [q q]` (4.7). -/
noncomputable def capM (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (staticIID ρ + rate q.1 qubit).Ge (rate q.2 ebit)}

/-- The **noisy teleportation capacity region** `C_NTP(ρ^{AB})` (p. 107): the pairs `(R, Q)` with
`R ≥ 0`, `Q ≥ 0` and `⟨ρ^{AB}⟩ + R [c → c] ≥ Q [q → q]` (4.12). -/
noncomputable def capNTP (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (staticIID ρ + rate q.1 cbit).Ge (rate q.2 qubit)}

/-- The **entanglement distillation capacity region** `C_ED(ρ^{AB})` (p. 109): the pairs `(R, E)`
with `R ≥ 0`, `E ≥ 0` and `⟨ρ^{AB}⟩ + R [c → c] ≥ E [q q]` (4.18). -/
noncomputable def capED (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (staticIID ρ + rate q.1 cbit).Ge (rate q.2 ebit)}

end Operational

/-- The **regularized closure** `closure(⋃_{l=1}^∞ (1/l) C(l))` of a family of one-shot regions
`C(l) = C̃^{(1)}((ρ^{AB})^{⊗l})` (Theorems 4.6–4.9). -/
def regularize (C : ℕ → Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  closure (⋃ (l : ℕ) (_ : 1 ≤ l), (l : ℝ)⁻¹ • C l)

section OneShot

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The state (4.6), `σ^{XA′B} = Σ_x p_x |x⟩⟨x|^X ⊗ E_x^{A→A′}(ρ^{AB})`, on the layout
`X × (A′ × (B × E))` with trivial environment `E = Unit`. -/
noncomputable def nsdState {m k : ℕ} (p : Fin m → ℝ) (Eops : Fin m → MatrixMap A (Fin k) ℂ)
    (ρ : Matrix (A × B) (A × B) ℂ) :=
  instrState (fun x => (p x : ℂ) • Eops x) (envUnit ρ)

/-- `max_σ {I(A′⟩BX)_σ : H(A′|X)_σ ≤ Q}` of Theorem 4.6 (p. 105), as a supremum over every
ensemble of operations `(p_x, E_x)`, `E_x : A → A′`, with `σ` of the form (4.6). -/
noncomputable def nsdValue (ρ : Matrix (A × B) (A × B) ℂ) (Q : ℝ) : EReal :=
  ⨆ (m : ℕ) (k : ℕ) (p : Fin m → ℝ) (Eops : Fin m → MatrixMap A (Fin k) ℂ)
    (_ : IsEnsembleOps p Eops) (_ : condEntPX (nsdState p Eops ρ) ≤ Q),
    ((cohInfoBX (nsdState p Eops ρ) : ℝ) : EReal)

/-- The one-shot region `C̃^{(1)}_NSD(ρ^{AB})` (p. 105): all `(Q, R)` with `R ≥ 0`, `Q ≥ 0` and
`R ≤ Q + max_σ {I(A′⟩BX)_σ : H(A′|X)_σ ≤ Q}`. -/
noncomputable def nsdOneShot (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.2 ∧ 0 ≤ q.1 ∧ (q.2 : EReal) ≤ (q.1 : EReal) + nsdValue ρ q.1}

/-- The state (4.9) after regrouping, `σ^{XA′BEE′} = Σ_x p_x |x⟩⟨x|^X ⊗ U_x^{A→A′E′}(ψ^{ABE})`,
on the layout `X × (A′ × (B × (E′ × E)))`. -/
noncomputable def motherState {m k k' e : ℕ} (p : Fin m → ℝ)
    (U : Fin m → Matrix (Fin k × Fin k') A ℂ) (ψ : A × (B × Fin e) → ℂ) :=
  moveEnv (instrState (fun x => (p x : ℂ) • MatrixMap.conj (U x)) (pureProj ψ))

/-- `max_σ {I(A′⟩BX)_σ : ½ I(A′; EE′|X)_σ ≤ Q}` of Theorem 4.7, Eq. (4.8) (p. 107), over every
purification `|ψ⟩^{ABE} ⊇ ρ^{AB}` and every ensemble of isometries `(p_x, U_x)`,
`U_x : A → A′E′`, with `σ` of the form (4.9). -/
noncomputable def motherValue (ρ : Matrix (A × B) (A × B) ℂ) (Q : ℝ) : EReal :=
  ⨆ (m : ℕ) (k : ℕ) (k' : ℕ) (e : ℕ) (ψ : A × (B × Fin e) → ℂ) (_ : IsPurification ψ ρ)
    (p : Fin m → ℝ) (U : Fin m → Matrix (Fin k × Fin k') A ℂ) (_ : IsEnsembleIsom p U)
    (_ : (1 / 2 : ℝ) * condMutInfoPE (motherState p U ψ) ≤ Q),
    ((cohInfoBX (motherState p U ψ) : ℝ) : EReal)

/-- The one-shot region `C̃^{(1)}_M(ρ^{AB})` (p. 107): all `(Q, E)` with `Q ≥ 0`, `E ≥ 0` and
`E ≤ Q + max_σ {I(A′⟩BX)_σ : ½ I(A′; EE′|X)_σ ≤ Q}` (4.8). -/
noncomputable def motherOneShot (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.2 : EReal) ≤ (q.1 : EReal) + motherValue ρ q.1}

/-- The state (4.14), `σ^{XA′BE} = T(ψ^{ABE}) = Σ_x |x⟩⟨x|^X ⊗ T_x(ψ^{ABE})`, on the layout
`X × (A′ × (B × E))`. -/
noncomputable def ntpState {m k e : ℕ} (T : Fin m → MatrixMap A (Fin k) ℂ)
    (ψ : A × (B × Fin e) → ℂ) :=
  instrState T (pureProj ψ)

/-- `max_σ {I(A′⟩BX)_σ : I(A′;B|X)_σ + I(X;BE)_σ ≤ R}` of Theorem 4.8, Eq. (4.13) (p. 108), over
every purification `|ψ⟩^{ABE} ⊇ ρ^{AB}` and every instrument `T : A → A′X`, with `σ` of the form
(4.14). -/
noncomputable def ntpValue (ρ : Matrix (A × B) (A × B) ℂ) (R : ℝ) : EReal :=
  ⨆ (m : ℕ) (k : ℕ) (e : ℕ) (ψ : A × (B × Fin e) → ℂ) (_ : IsPurification ψ ρ)
    (T : Fin m → MatrixMap A (Fin k) ℂ) (_ : IsInstrument T)
    (_ : condMutInfoPB (ntpState T ψ) + mutInfoXBE (ntpState T ψ) ≤ R),
    ((cohInfoBX (ntpState T ψ) : ℝ) : EReal)

/-- The one-shot region `C̃^{(1)}_NTP(ρ^{AB})` (p. 108): all `(R, Q)` with `R ≥ 0`, `Q ≥ 0` and
`Q ≤ max_σ {I(A′⟩BX)_σ : I(A′;B|X)_σ + I(X;BE)_σ ≤ R}` (4.13). -/
noncomputable def ntpOneShot (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.2 : EReal) ≤ ntpValue ρ q.1}

/-- The state (4.20) before regrouping, `σ^{XA′E′BE} = T′(ψ^{ABE}) = Σ_x |x⟩⟨x|^X ⊗ K_x ψ K_x†`,
on the layout `X × ((A′ × E′) × (B × E))`. -/
noncomputable def edState0 {m k k' e : ℕ} (K : Fin m → Matrix (Fin k × Fin k') A ℂ)
    (ψ : A × (B × Fin e) → ℂ) :=
  instrState (fun x => MatrixMap.conj (K x)) (pureProj ψ)

/-- `max_σ {I(A′⟩BX)_σ : I(A′;EE′|X)_σ + I(X;BE)_σ ≤ R}` of Theorem 4.9, Eq. (4.19) (p. 109), over
every purification `|ψ⟩^{ABE} ⊇ ρ^{AB}` and every instrument `T : A → A′E′X` with pure quantum
output (Kraus operators `K_x : A → A′E′`), with `σ` of the form (4.20). `I(A′⟩BX)` and
`I(A′;EE′|X)` are read on the regrouped state (`E′` beside `E`); `I(X;BE)` involves the purifying
environment `E` only. -/
noncomputable def edValue (ρ : Matrix (A × B) (A × B) ℂ) (R : ℝ) : EReal :=
  ⨆ (m : ℕ) (k : ℕ) (k' : ℕ) (e : ℕ) (ψ : A × (B × Fin e) → ℂ) (_ : IsPurification ψ ρ)
    (K : Fin m → Matrix (Fin k × Fin k') A ℂ) (_ : IsPureOutputInstrument K)
    (_ : condMutInfoPE (moveEnv (edState0 K ψ)) + mutInfoXBE (edState0 K ψ) ≤ R),
    ((cohInfoBX (moveEnv (edState0 K ψ)) : ℝ) : EReal)

/-- The one-shot region `C̃^{(1)}_ED(ρ^{AB})` (p. 109): all `(R, E)` with `R ≥ 0`, `E ≥ 0` and
`E ≤ max_σ {I(A′⟩BX)_σ : I(A′;EE′|X)_σ + I(X;BE)_σ ≤ R}` (4.19). -/
noncomputable def edOneShot (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.2 : EReal) ≤ edValue ρ q.1}

end OneShot

section Regularized

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- `C̃_NSD(ρ^{AB}) := closure(⋃_{l ≥ 1} (1/l) C̃^{(1)}_NSD((ρ^{AB})^{⊗l}))` (Theorem 4.6). -/
noncomputable def nsdRegion (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  regularize (fun l => nsdOneShot (bipPow ρ l))

/-- `C̃_M(ρ^{AB}) := closure(⋃_{l ≥ 1} (1/l) C̃^{(1)}_M((ρ^{AB})^{⊗l}))` (Theorem 4.7). -/
noncomputable def motherRegion (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  regularize (fun l => motherOneShot (bipPow ρ l))

/-- `C̃_NTP(ρ^{AB}) := closure(⋃_{l ≥ 1} (1/l) C̃^{(1)}_NTP((ρ^{AB})^{⊗l}))` (Theorem 4.8). -/
noncomputable def ntpRegion (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  regularize (fun l => ntpOneShot (bipPow ρ l))

/-- `C̃_ED(ρ^{AB}) := closure(⋃_{l ≥ 1} (1/l) C̃^{(1)}_ED((ρ^{AB})^{⊗l}))` (Theorem 4.9). -/
noncomputable def edRegion (ρ : Matrix (A × B) (A × B) ℂ) : Set (ℝ × ℝ) :=
  regularize (fun l => edOneShot (bipPow ρ l))

end Regularized

end HarrowThesis.Tradeoffs


