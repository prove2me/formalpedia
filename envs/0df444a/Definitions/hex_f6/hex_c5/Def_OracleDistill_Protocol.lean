-- Prove2me | Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
-- name    : OracleDistill_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:21.701371+00:00
-- url     : https://prove2.me/theorems/f6c5f937-1d73-5522-81df-dd3b288973d6
-- title:
--   OD protocols (Eq. (9)), distillation with precision ϵ, pre-query subspaces, KLC, Christoffel function, oracle families and pair tests
-- statement:
--   An OD protocol with T queries: an ancilla state ρ_A and label-independent unitaries U_0, …, U_T; its distilled oracle Tr_A ∘ U_T ∘ (Λ ⊗ I) ∘ ⋯ ∘ U_0 ∘ (· ⊗ ρ_A); it distills a family with precision ϵ when every label is within diamond distance ϵ. The protocol with purified ancilla |A⟩, the pre-query isometries and projectors P_{t,f}, the pair-test states, the KLC P Z^aZ^b P = C_{ab}P for |a|, |b| ≤ r, the character vectors v(z), the Christoffel function Λ_C(z) = min{uᵀCu : uᵀv(z) = 1}, Grover, fixed-period Simon and balanced families, pair weights μ and l_z, the averaged Grover pair-test progress W̄, and the process V_T ∘ Λ_T ∘ ⋯ ∘ Λ_1 ∘ V_0 of Lemma 3.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Sec. III, Eqs. (7)-(9), p. 6; Sec. V, Eqs. (38)-(40), pp. 16-17; Appendix F, Eqs. (F1)-(F15), (F24)-(F25), pp. 80-84

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles

/-!
# Oracle Distillation — OD protocols (Eq. (9)) and the objects of the lower bounds (Sec. V, App. F)

R. Shen and S. Choi, *Oracle Distillation*, arXiv:2609.31596v1: Sec. III, Eqs. (7)-(9) (PDF 6);
Sec. V, Eqs. (38)-(40) (PDF 16-17); Appendix F, Eqs. (F1)-(F15), (F24)-(F26) (PDF 80-84).

An OD protocol (Eq. (9)) on the oracle space `O` uses an ancilla space `A` in a state `ρ_A` and
label-independent unitaries `U_0, …, U_T` on `O ⊗ A`; with raw oracle `Λ` it outputs
`Ô = Tr_A ∘ U_T ∘ (Λ ⊗ I_A) ∘ U_{T-1} ∘ ⋯ ∘ (Λ ⊗ I_A) ∘ U_0 ∘ (· ⊗ ρ_A)`; its query complexity is
`T`. The arbitrary untouched auxiliary space `H'` of the input is accounted for by the diamond norm.
-/

noncomputable section
open Matrix
open scoped Kronecker

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- The unitary `U_t` (as a matrix) of a family indexed by `Fin (T+1)`, and `1` beyond `T`. -/
def uAt {S : Type} [Fintype S] [DecidableEq S] {T : ℕ}
    (U : Fin (T + 1) → Matrix.unitaryGroup S ℂ) (t : ℕ) : Matrix S S ℂ :=
  if h : t < T + 1 then (U ⟨t, h⟩ : Matrix S S ℂ) else 1

/-- The state of the protocol after `U_t` and `t` raw queries, as a map from the input:
`U_t ∘ (Λ ⊗ I_A) ∘ ⋯ ∘ (Λ ⊗ I_A) ∘ U_0 ∘ (· ⊗ ρ_A)`. -/
def odRunAux {O A : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] {T : ℕ}
    (anc : Matrix A A ℂ) (U : Fin (T + 1) → Matrix.unitaryGroup (O × A) ℂ)
    (Λ : Superop O O) : ℕ → Superop O (O × A)
  | 0 => conjChan (uAt U 0) ∘ₗ appendRight anc
  | t + 1 => conjChan (uAt U (t + 1)) ∘ₗ tensorMap Λ (idS A) ∘ₗ odRunAux anc U Λ t

/-- The distilled oracle of Eq. (9):
`Ô = Tr_A ∘ U_T ∘ (Λ ⊗ I_A) ∘ U_{T-1} ∘ ⋯ ∘ (Λ ⊗ I_A) ∘ U_0 ∘ (· ⊗ ρ_A)`, with `T` queries to `Λ`. -/
def odRun {O A : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] {T : ℕ}
    (anc : Matrix A A ℂ) (U : Fin (T + 1) → Matrix.unitaryGroup (O × A) ℂ)
    (Λ : Superop O O) : Superop O O :=
  ptraceRight ∘ₗ odRunAux anc U Λ T

/-- The process `V_t ∘ Λ_t ∘ ⋯ ∘ V_1 ∘ Λ_1 ∘ V_0` after `t` of the channels `Λ` (Lemma 3, PDF 30);
`Λ` is indexed by `Fin T` (the paper's `Λ_1, …, Λ_T`). -/
def chainAux {S : Type} [Fintype S] [DecidableEq S] {T : ℕ} (V : Fin (T + 1) → Superop S S)
    (Λ : Fin T → Superop S S) : ℕ → Superop S S
  | 0 => V ⟨0, Nat.succ_pos T⟩
  | t + 1 => (if h : t + 1 < T + 1 then V ⟨t + 1, h⟩ else idS S) ∘ₗ
      (if h : t < T then Λ ⟨t, h⟩ else idS S) ∘ₗ chainAux V Λ t

/-- The whole process `V_T ∘ Λ_T ∘ V_{T-1} ∘ ⋯ ∘ Λ_1 ∘ V_0` (Lemma 3, PDF 30). -/
def chainChan {S : Type} [Fintype S] [DecidableEq S] {T : ℕ} (V : Fin (T + 1) → Superop S S)
    (Λ : Fin T → Superop S S) : Superop S S :=
  chainAux V Λ T

/-- An OD protocol with query complexity `T` (Eq. (9), PDF 6): an ancilla state `ρ_A` and unitaries
`U_0, …, U_T` on `O ⊗ A`, none depending on the oracle label. -/
structure ODProtocol (O A : Type) [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
    (T : ℕ) where
  /-- the ancilla state `ρ_A` -/
  anc : Matrix A A ℂ
  /-- `ρ_A` is a state -/
  anc_density : IsDensity anc
  /-- the unitaries `U_0, …, U_T` -/
  U : Fin (T + 1) → Matrix.unitaryGroup (O × A) ℂ

/-- The distilled oracle `Ô_i` produced from the raw oracle `Λ = O^raw_i` (Eq. (9)). -/
def ODProtocol.run {O A : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] {T : ℕ}
    (P : ODProtocol O A T) (Λ : Superop O O) : Superop O O :=
  odRun P.anc P.U Λ

/-- `P` distills the family `{raw i}_{i ∈ S}` into `{target i}_{i ∈ S}` with precision `ϵ`
(Eq. (8), PDF 6): `‖Ô_i - O^target_i‖⋄ ≤ ϵ` for every label `i ∈ S`. -/
def ODProtocol.Distills {O A ι : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
    {T : ℕ} (P : ODProtocol O A T) (raw target : ι → Superop O O) (S : Set ι) (ϵ : ℝ) : Prop :=
  ∀ i ∈ S, dnorm (P.run (raw i) - target i) ≤ ϵ

/-- An OD protocol whose ancilla state is a pure state `|A⟩` (Sec. V, PDF 16: the ancilla state of
Eq. (9) purified to `|A⟩`). -/
structure PureODProtocol (O A : Type) [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
    (T : ℕ) where
  /-- the purified ancilla state `|A⟩` -/
  anc : A → ℂ
  /-- `|A⟩` is a unit vector -/
  anc_unit : IsUnitVec anc
  /-- the unitaries `U_0, …, U_T` -/
  U : Fin (T + 1) → Matrix.unitaryGroup (O × A) ℂ

/-- The distilled oracle of a protocol with pure ancilla `|A⟩` (Eq. (9) with `ρ_A = |A⟩⟨A|`). -/
def PureODProtocol.run {O A : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
    {T : ℕ} (P : PureODProtocol O A T) (Λ : Superop O O) : Superop O O :=
  odRun (proj P.anc) P.U Λ

/-- `P` distills `{raw i}_{i ∈ S}` into `{target i}_{i ∈ S}` with precision `ϵ` (Eq. (8)). -/
def PureODProtocol.Distills {O A ι : Type} [Fintype O] [DecidableEq O] [Fintype A]
    [DecidableEq A] {T : ℕ} (P : PureODProtocol O A T) (raw target : ι → Superop O O)
    (S : Set ι) (ϵ : ℝ) : Prop :=
  ∀ i ∈ S, dnorm (P.run (raw i) - target i) ≤ ϵ

/-- The isometry `U_t (G ⊗ I) U_{t-1} ⋯ (G ⊗ I) U_0 (· ⊗ |A⟩) : H_O → H_O ⊗ H_A` of the run whose
queries all apply the unitary `G` (PDF 16, Eq. (F15)); `t` queries precede it. -/
def PureODProtocol.isoAfter {O A : Type} [Fintype O] [DecidableEq O] [Fintype A]
    [DecidableEq A] {T : ℕ} (P : PureODProtocol O A T) (G : Matrix O O ℂ) :
    ℕ → Matrix (O × A) O ℂ
  | 0 => uAt P.U 0 * (Matrix.of fun (oa : O × A) (o : O) => if oa.1 = o then P.anc oa.2 else 0)
  | t + 1 => uAt P.U (t + 1) * (G ⊗ₖ (1 : Matrix A A ℂ)) * PureODProtocol.isoAfter P G t

/-- The projector `P_{t,f}` onto the pre-query subspace of the `(t+1)`-th query (`t = 0, …, T-1`)
of the run with the ideal oracle `G = O_f` (Sec. V, PDF 16): the image of
`U_t O_f U_{t-1} ⋯ O_f U_0 (· ⊗ |A⟩)`. (The paper's `P_{t,f}` is `preQueryProj P O_f (t-1)`.) -/
def PureODProtocol.preQueryProj {O A : Type} [Fintype O] [DecidableEq O] [Fintype A]
    [DecidableEq A] {T : ℕ} (P : PureODProtocol O A T) (G : Matrix O O ℂ) (t : ℕ) :
    Matrix (O × A) (O × A) ℂ :=
  P.isoAfter G t * (P.isoAfter G t)ᴴ

/-- The purified state `|ψ^{t+1}⟩ = U_t O ⋯ O U_0 (|ψ₀⟩ ⊗ |A⟩)` of the run with input `|ψ₀⟩`
(Eq. (F15), PDF 82; the paper's `|ψ^t⟩` is `stateAfter P G ψ₀ (t-1)`). -/
def PureODProtocol.stateAfter {O A : Type} [Fintype O] [DecidableEq O] [Fintype A]
    [DecidableEq A] {T : ℕ} (P : PureODProtocol O A T) (G : Matrix O O ℂ) (ψ₀ : O → ℂ)
    (t : ℕ) : O × A → ℂ :=
  P.isoAfter G t *ᵥ ψ₀

/-! ## Knill–Laflamme conditions and the Christoffel function (Eqs. (38), (A1), (F1)-(F8)) -/

/-- The correctable `Z` errors of weight at most `r` on `n` qubits, `K_r = {a : |a| ≤ r}`. -/
abbrev Kr (n r : ℕ) := {a : Bits n // weight a ≤ r}

/-- `Z^a` on the `n` designated qubits of `Bits n × E`, identity on `E`. -/
def zOn {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (a : Bits n) :
    Matrix (Bits n × E) (Bits n × E) ℂ :=
  zStr a ⊗ₖ (1 : Matrix E E ℂ)

/-- `Π_z = |z⟩⟨z|` on the `n` designated qubits of `Bits n × E`, identity on `E` (PDF 80). -/
def piOn {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (z : Bits n) :
    Matrix (Bits n × E) (Bits n × E) ℂ :=
  proj (ket z) ⊗ₖ (1 : Matrix E E ℂ)

/-- An orthogonal projector. -/
def IsProj {S : Type} [Fintype S] (P : Matrix S S ℂ) : Prop := Pᴴ = P ∧ P * P = P

/-- The Knill–Laflamme conditions for all `Z` errors of weight at most `r` on the `n` designated
qubits (Eqs. (38), (F1)): `P Z^a Z^b P = C_{a,b} P` for `|a|, |b| ≤ r`; `C` is the KL matrix. -/
def KLC {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (r : ℕ)
    (P : Matrix (Bits n × E) (Bits n × E) ℂ) (C : Matrix (Kr n r) (Kr n r) ℂ) : Prop :=
  ∀ a b : Kr n r, P * (zOn a.1 * zOn b.1) * P = C a b • P

/-- The character vector `v(z)_a = χ_a(z) = (-1)^{a·z}`, `|a| ≤ r` (PDF 80). -/
def vchar {n : ℕ} (r : ℕ) (z : Bits n) : Kr n r → ℝ := fun a => (-1 : ℝ) ^ dotB a.1 z

/-- The Christoffel function `Λ_C(z) = min{uᵀ C u : u ∈ ℝ^{M_r}, uᵀ v(z) = 1}` (Eq. (F8), PDF 81).
(`C` is real and positive semidefinite for every KL matrix of a nonzero codespace, Lemma 35; the
quadratic form is read through its real part.) -/
def christoffel {n r : ℕ} (C : Matrix (Kr n r) (Kr n r) ℂ) (z : Bits n) : ℝ :=
  sInf {t : ℝ | ∃ u : Kr n r → ℝ, ∑ a, u a * vchar r z a = 1 ∧
    t = (∑ a, ∑ b, (u a : ℂ) * C a b * (u b : ℂ)).re}

/-- Regrouping the protocol space `(index × response) × ancilla` as `index × (response × ancilla)`. -/
def regroup (n m : ℕ) (A : Type) : (Bits n × Bits m) × A ≃ Bits n × (Bits m × A) :=
  Equiv.prodAssoc _ _ _

/-- The pre-query projector `P_{t,f}` of a protocol on `Bits n × Bits m`, written on
`Bits n × (Bits m × A)` so that `Z` errors act on the index register. -/
def PureODProtocol.preProj {n m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {T : ℕ}
    (P : PureODProtocol (Bits n × Bits m) A T) (f : Bits n → Bits m) (t : ℕ) :
    Matrix (Bits n × (Bits m × A)) (Bits n × (Bits m × A)) ℂ :=
  reindex (regroup n m A) (regroup n m A) (P.preQueryProj (boolOracleU f) t)

/-! ## Oracle families (Sec. V, App. F 3) -/

/-- The Grover function `f_x(z) = δ_{x,z}` with one response bit (PDF 16, 84). -/
def groverFun {n : ℕ} (x : Bits n) : Bits n → Bits 1 := fun z _ => decide (z = x)

/-- The Grover label set `F_G`: functions `{0,1}^n → {0,1}` with exactly one marked element. -/
def groverSet (n : ℕ) : Set (Bits n → Bits 1) := Set.range (groverFun (n := n))

/-- The fixed-period Simon functions `F^Sim_s`: `f(x) = f(y) ⟺ x ⊕ y ∈ {0^n, s}` (Corollary 2b.2). -/
def simonSet (n : ℕ) (s : Bits n) : Set (Bits n → Bits n) :=
  {f | ∀ x y, f x = f y ↔ (xorB x y = zeroB n ∨ xorB x y = s)}

/-- The balanced functions `F_B`: `|f^{-1}(1)| = N/2` (Corollary 2b.3). -/
def balancedSet (n : ℕ) : Set (Bits n → Bits 1) :=
  {f | 2 * (Finset.univ.filter fun x => f x 0 = true).card = 2 ^ n}

/-- Weights `μ(f,g) ≥ 0` on the ordered pairs of distinct functions of `F₀`, summing to one (PDF 17). -/
def IsPairWeights {n m : ℕ} (F0 : Set (Bits n → Bits m))
    (μ : (Bits n → Bits m) × (Bits n → Bits m) → ℝ) : Prop :=
  (∀ fg, 0 ≤ μ fg) ∧ (∀ fg, μ fg ≠ 0 → fg.1 ∈ F0 ∧ fg.2 ∈ F0 ∧ fg.1 ≠ fg.2) ∧ ∑ fg, μ fg = 1

/-- `l_z = ∑_{(f,g)} μ(f,g) 1_{f(z) ≠ g(z)}` (Eq. (40), PDF 17). -/
def lz {n m : ℕ} (μ : (Bits n → Bits m) × (Bits n → Bits m) → ℝ) (z : Bits n) : ℝ :=
  ∑ fg, μ fg * (if fg.1 z ≠ fg.2 z then 1 else 0)

/-- The pair-test input `|x₀⟩|+⟩^{⊗m}` (PDF 82). -/
def pairInput {n m : ℕ} (x0 : Bits n) : Bits n × Bits m → ℂ :=
  fun zy => ket x0 zy.1 * plusState m zy.2

/-- The average progress `W̄` of the Grover pair tests (Eqs. (F24)-(F25), PDF 84) after the protocol
has made `t` queries (the paper's `W̄(t+1)`):
`(1/(N(N-1))) ∑_{x ≠ y} Re⟨ψ_{f_x|(f_x,f_y)} | ψ_{f_y|(f_x,f_y)}⟩` with `x₀ = x`. -/
def PureODProtocol.avgProgress {n : ℕ} {A : Type} [Fintype A] [DecidableEq A] {T : ℕ}
    (P : PureODProtocol (Bits n × Bits 1) A T) (t : ℕ) : ℝ :=
  (1 / ((2 : ℝ) ^ n * ((2 : ℝ) ^ n - 1))) *
    ∑ x : Bits n, ∑ y : Bits n, if x = y then 0 else
      (ip (P.stateAfter (boolOracleU (groverFun x)) (pairInput x) t)
          (P.stateAfter (boolOracleU (groverFun y)) (pairInput x) t)).re

end OracleDistill


