-- Prove2me | Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
-- name    : FaginSpectra_Classes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:09.196404+00:00
-- url     : https://prove2.me/theorems/bf6443e9-e535-5c06-931b-6271d777e5df
-- title:
--   $\mathrm P$, $\mathrm{NP}$, $\mathrm P_1$, $\mathrm{NP}_1$ (corrected: $\mathrm{NP}$, $\Pi$, $\Pi_1$ boundary bounds), real time, $\Pi$, $\Pi_1$, reducibility $\propto,\propto_1$ and completeness
-- statement:
--   $\mathrm P$ ($\mathrm{NP}$): languages recognizable (non)deterministically in time $l\mapsto(l+1)^k$ for some positive integer $k$. $\mathrm P_1$ ($\mathrm{NP}_1$): in time $l\mapsto2^{kl}$. Real time: time $l\mapsto l+1$. `NPeqP`, `NP1eqP1`: the classes agree on languages over every finite alphabet; `NPClosedCompl`, `NP1ClosedCompl`: closed under complement over every finite alphabet. A one-tape deterministic machine computes the value $v$ at $w$ within $t$ steps if from $\bar w$ it enters $q_A$ within $t$ steps with tape contents $v$ followed only by non-output symbols. $f\in\Pi$ on a domain $D$: computable on $D$ by a one-tape deterministic machine in time $(l+2)^k$. $f\in\Pi_1$ on $D$: computable on $D$ in time $2^{k(l+1)}$ with $\mathrm{len}(f(w))\le c\,(\mathrm{len}(w)+1)$. $B\propto A$ ($B\propto_1A$): a total $f:\Sigma_2^*\to\Sigma_1^*$ in $\Pi$ ($\Pi_1$) with $x\in B\iff f(x)\in A$. $A$ is $\mathrm{NP}$ ($\mathrm{NP}_1$)-complete if $A\in\mathrm{NP}$ ($\mathrm{NP}_1$) and every $\mathrm{NP}$ ($\mathrm{NP}_1$) language over every finite alphabet reduces to $A$ by $\propto$ ($\propto_1$).
--
--   **Formalization Note** Corrections of boundary conventions (evidence in DISPROOF.md): (1) the printed bound $l\mapsto l^k$ for $\mathrm P$, $\mathrm{NP}$ and $\Pi$ allows 0 steps at $l=0$ and 1 step at $l=1$; a machine that accepts a one-letter word $w$ in one step accepts every word beginning with $w$, so literally $\{0\}\notin\mathrm{NP}$ while its complement is in $\mathrm P$, against the paper's Theorem 4; the bound for $\mathrm P$, $\mathrm{NP}$ is $(l+1)^k$ here, which agrees with the printed classes on words of length $\ge2$ up to $k$. (2) For $\Pi$ even $(l+1)^k$ leaves one step at $\Lambda$, so $\mathrm{len}\,f(\Lambda)\le1$ and no $\propto$-reduction maps $\Sigma^*$ to UNIV or REAL (Theorems 21(1), 36); the bound for $\Pi$ is $(l+2)^k$, the printed class on inputs of length $\ge2$ up to $k$. (3) The printed $\Pi_1$ bounds $\mathrm{len}(f(w))\le c\,\mathrm{len}(w)$ and time $2^{kl}$ (one step at $\Lambda$) make Theorem 21(2) false; they are $c\,(\mathrm{len}(w)+1)$ and $2^{k(l+1)}$ here. Reading: the output convention for function computation (the page only says 'it is clear how to modify our definitions').
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, P, NP, P1, NP1, real time, Π, Π1 (Section 3, PDF 10), pp. 51, 62-63 (PDF 10, 21-22)

import Definitions.hex_81.hex_8d.Def_FaginSpectra_TM

set_option autoImplicit false

/-!
# `P`, `NP`, `P₁`, `NP₁`, `Π`, `Π₁`, reducibility and completeness (Fagin 1974, pp. 51, 62–63)

PDF 10 (classes, `Π`, `Π₁`) and PDF 21–22 (`∝`, `∝₁`, completeness).

**Corrections of boundary conventions** (declared; see `MODERATION_NOTES.md`).
* `P`, `NP`: the printed bound `l ↦ lᵏ` allows `0` steps on the empty word and `1` step on
  words of length `1`. A machine that accepts a one-letter word `w` within one step accepts every
  word beginning with `w`, so e.g. `{0} ∉ NP` and `{Λ} ∉ NP` literally, while their complements
  are in `P`, contradicting the paper's Theorem 4 (`P` is closed under complement). The bound is
  `l ↦ (l + 1)ᵏ` here: for `l ≥ 2`, `(l + 1)ᵏ ≤ l²ᵏ`, so the classes agree with the printed ones
  on every word of length `≥ 2` up to changing `k`.
* `Π`: with `l ↦ lᵏ` the value at `Λ` is produced in `0` steps (`f(Λ) = Λ`); with `(l + 1)ᵏ`
  still in `1` step (`len f(Λ) ≤ 1`), and then no reduction `∝` maps `Σ*` to `UNIV` (no
  one-digit numeral is in `UNIV`) or to `REAL` (no word of length `≤ 1` is in `REAL`). The bound
  is `l ↦ (l + 2)ᵏ` here: for `l ≥ 2`, `(l + 2)ᵏ ≤ l²ᵏ`, so `Π` agrees with the printed class on
  inputs of length `≥ 2` up to changing `k`, and any fixed value is allowed at `Λ`.
* `Π₁`: the printed length bound `len(f(w)) ≤ c · len(w)` forces `f(Λ) = Λ`, and the printed time
  `2^{k·0} = 1` at `Λ` still forces `len f(Λ) ≤ 1`, so no reduction `∝₁` maps `Σ*` to `UNIV₁`
  (Theorem 21(2) would fail at `Λ`). The bounds are `len(f(w)) ≤ c · (len(w) + 1)` and time
  `l ↦ 2^{k(l+1)}` here; for nonempty `w` they are the printed ones up to doubling `c` and `k`.

Function computation (p. 51, "it is clear how to modify our definitions"): a one-tape
deterministic machine computes the value `v` at `w` within `t` steps when, from `w̄`, it enters
`q_A` within `t` steps with tape contents `v` followed only by symbols that are not output
symbols (the machine cannot print blanks, so it erases by overwriting with a non-output symbol).
-/

namespace FaginSpectra

/-- `P` (p. 51): `A` is recognizable deterministically in time `l ↦ (l + 1)ᵏ` for some positive
integer `k` (corrected boundary, see the module docstring). -/
def P {α : Type} (A : Set (List α)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ DRecTime A (fun l => (l + 1) ^ k)

/-- `NP` (p. 51): `A` is recognizable nondeterministically in time `l ↦ (l + 1)ᵏ` for some
positive integer `k` (corrected boundary). -/
def NP {α : Type} (A : Set (List α)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ NRecTime A (fun l => (l + 1) ^ k)

/-- `P₁` (p. 51): recognizable deterministically in time `l ↦ 2^{kl}`, `k` a positive integer. -/
def P1 {α : Type} (A : Set (List α)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ DRecTime A (fun l => 2 ^ (k * l))

/-- `NP₁` (p. 51): recognizable nondeterministically in time `l ↦ 2^{kl}`. -/
def NP1 {α : Type} (A : Set (List α)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ NRecTime A (fun l => 2 ^ (k * l))

/-- `A` is recognizable in real time (p. 51): in time `l ↦ l + 1`. -/
def RealTime {α : Type} (A : Set (List α)) : Prop := NRecTime A (fun l => l + 1)

/-- `NP = P`: the two classes agree on languages over every finite alphabet. -/
def NPeqP : Prop := ∀ (α : Type) [Finite α] (A : Set (List α)), NP A ↔ P A

/-- `NP₁ = P₁`. -/
def NP1eqP1 : Prop := ∀ (α : Type) [Finite α] (A : Set (List α)), NP1 A ↔ P1 A

/-- `NP` is closed under complement (complements `Σ* ∖ A` in the alphabet of `A`). -/
def NPClosedCompl : Prop := ∀ (α : Type) [Finite α] (A : Set (List α)), NP A → NP Aᶜ

/-- `NP₁` is closed under complement. -/
def NP1ClosedCompl : Prop := ∀ (α : Type) [Finite α] (A : Set (List α)), NP1 A → NP1 Aᶜ

/-- The one-tape machine `M` computes the value `v` at `w` within `t` steps, with output symbols
`out : γ → Γ`: from `w̄` it reaches `q_A` within `t` steps with tape contents `out(v)` followed
only by non-output symbols. -/
def NTM.ComputesWithin {β γ : Type} (M : NTM β) (out : γ → M.Γ) (w : List β) (v : List γ)
    (t : ℕ) : Prop :=
  ∃ n ≤ t, ∃ I : Fin (n + 1) → M.ID, I 0 = M.init w ∧ (I (Fin.last n)).q = M.qA ∧ M.IsRun n I ∧
    ∃ junk : List M.Γ, (I (Fin.last n)).tape ⟨0, M.one_le_m⟩ = v.map out ++ junk ∧
      ∀ x ∈ junk, x ∉ Set.range out

/-- `f`, on the domain `D`, is computable by a one-tape deterministic machine in time `T`. -/
def ComputableOnIn {β γ : Type} (D : Set (List β)) (f : List β → List γ) (T : ℕ → ℕ) : Prop :=
  ∃ (M : NTM β) (out : γ → M.Γ), M.m = 1 ∧ M.IsDeterministic ∧ Function.Injective out ∧
    (∀ c, out c ≠ M.B) ∧ ∀ w ∈ D, M.ComputesWithin out w (f w) (T w.length)

/-- `f ∈ Π` on the domain `D` (p. 51): computable by a one-tape deterministic Turing machine in
polynomial time `l ↦ (l + 2)ᵏ` (corrected boundary). -/
def InPiOn {β γ : Type} (D : Set (List β)) (f : List β → List γ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ComputableOnIn D f (fun l => (l + 2) ^ k)

/-- `f ∈ Π₁` on the domain `D` (p. 51): computable by a one-tape deterministic Turing machine in
exponential time `l ↦ 2^{k(l+1)}`, with `len(f(w)) ≤ c · (len(w) + 1)` on `D` (corrected
boundaries). -/
def InPi1On {β γ : Type} (D : Set (List β)) (f : List β → List γ) : Prop :=
  (∃ k : ℕ, 0 < k ∧ ComputableOnIn D f (fun l => 2 ^ (k * (l + 1)))) ∧
    ∃ c : ℕ, ∀ w ∈ D, (f w).length ≤ c * (w.length + 1)

/-- `B ∝ A` (p. 62): some total `f : Σ₂* → Σ₁*` in `Π` with `x ∈ B ↔ f(x) ∈ A`. -/
def Reduces {α β : Type} (B : Set (List β)) (A : Set (List α)) : Prop :=
  ∃ f : List β → List α, InPiOn Set.univ f ∧ ∀ x, x ∈ B ↔ f x ∈ A

/-- `B ∝₁ A` (p. 62): some total `f : Σ₂* → Σ₁*` in `Π₁` with `x ∈ B ↔ f(x) ∈ A`. -/
def Reduces1 {α β : Type} (B : Set (List β)) (A : Set (List α)) : Prop :=
  ∃ f : List β → List α, InPi1On Set.univ f ∧ ∀ x, x ∈ B ↔ f x ∈ A

/-- `A` is `NP`-complete (p. 63): `A ∈ NP` and `B ∝ A` for every `B ∈ NP` over every finite
alphabet. -/
def NPComplete {α : Type} (A : Set (List α)) : Prop :=
  NP A ∧ ∀ (β : Type) [Finite β] (B : Set (List β)), NP B → Reduces B A

/-- `A` is `NP₁`-complete (p. 63): `A ∈ NP₁` and `B ∝₁ A` for every `B ∈ NP₁`. -/
def NP1Complete {α : Type} (A : Set (List α)) : Prop :=
  NP1 A ∧ ∀ (β : Type) [Finite β] (B : Set (List β)), NP1 B → Reduces1 B A

end FaginSpectra


