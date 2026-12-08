-- Prove2me | Definitions.hex_d5.hex_ee.Def_CovariantLearning_HayashiImpl
-- name    : CovariantLearning_HayashiImpl
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:37.454489+00:00
-- url     : https://prove2.me/theorems/d5eec294-a0c3-54f6-9323-0112a5f7d0b3
-- title:
--   The finite-qubit implementation of the Hayashi measurement: steps 1-3, the binned heterodyne measurement, the QHT accuracy hypothesis (328), readout and the ideal occupation encoder
-- statement:
--   # The finite-qubit implementation of the Hayashi measurement (Sec. 6.2)
--
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 6.2 (pp. 45-50): Fig. 5, steps 1-3,
--   Eqs. (306), (312)-(314), (328)-(330); Prop. 20 (p. 47).
--
--   The construction parameters of Lemmas 22-23 are explicit arguments (they are hypotheses of those
--   items): the step-1 map `B̃` (an isometry from the `t` input qudits into `2q` occupation registers
--   with `N` levels and a work register), the per-register QHT implementation `Ṽ` (an isometry from an
--   `N`-level occupation register into a grid register `Fin M` and a work register), the phase
--   `P = Σ_n (-i)ⁿ |n⟩⟨n|` on the registers `A_{i,1}`, and the computational-basis measurement of the
--   grid registers. Register `(i, 0)` carries the position quadrature `x_i`, register `(i, 1)` the
--   momentum quadrature `p_i`, `α_i = x_i + i p_i`.
-- source:
--   Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 6.2 (pp. 45-50, Fig. 5, Eqs. (306), (312)-(314), (328)-(330)), Prop. 20 (p. 47)

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_75.hex_bd.Def_CovariantLearning_Bosonic
import Definitions.hex_de.hex_40.Def_CovariantLearning_Circuits

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

noncomputable section

/-!
# The finite-qubit implementation of the Hayashi measurement (Sec. 6.2)

Yoshida, Okigami, Posta, Grinko, arXiv:2609.39280v1, Sec. 6.2 (pp. 45-50): Fig. 5, steps 1-3,
Eqs. (306), (312)-(314), (328)-(330); Prop. 20 (p. 47).

The construction parameters of Lemmas 22-23 are explicit arguments (they are hypotheses of those
items): the step-1 map `B̃` (an isometry from the `t` input qudits into `2q` occupation registers
with `N` levels and a work register), the per-register QHT implementation `Ṽ` (an isometry from an
`N`-level occupation register into a grid register `Fin M` and a work register), the phase
`P = Σ_n (-i)ⁿ |n⟩⟨n|` on the registers `A_{i,1}`, and the computational-basis measurement of the
grid registers. Register `(i, 0)` carries the position quadrature `x_i`, register `(i, 1)` the
momentum quadrature `p_i`, `α_i = x_i + i p_i`.
-/

namespace CovariantLearning

open MeasureTheory

attribute [local instance] Classical.propDecidable

section Steps

variable {Wk Wv : Type*} [Fintype Wk] [DecidableEq Wk] [Fintype Wv] [DecidableEq Wv]

/-- Occupation registers `A_{i,b}` with `N` levels each. -/
abbrev OccRegs (q N : ℕ) := Fin q × Fin 2 → Fin N

/-- The ideal step 1, `B_{t,2q} V_+^{⊗t}` (Lemma 19) written on the occupation registers with `N`
levels and the work register in the fixed state `w₀`. -/
def step1Ideal (t q N : ℕ) (w₀ : Wk) : Matrix (OccRegs q N × Wk) (Fin t → Fin q) ℂ :=
  Matrix.of fun p w =>
    if p.2 = w₀ then
      ∑ n : Occ t (Fin q × Fin 2),
        if ∀ r, ((n.1 r : ℕ) = (p.1 r : ℕ)) then (Bocc t (Fin q × Fin 2) * VplusT t q) n w else 0
    else 0

/-- The projector onto `Sym^t(ℂ^q)`, `(1/t!) Σ_σ π(σ)`. -/
def symProj (t q : ℕ) : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ :=
  ((t.factorial : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin t), permOp t (Fin q) σ

/-- The phase `P = Σ_n (-i)ⁿ |n⟩⟨n|` on register `(i, 1)` (identity on `(i, 0)`). -/
def phaseP {N : ℕ} (b : Fin 2) (n : Fin N) : ℂ := if b = 1 then (-Complex.I) ^ (n : ℕ) else 1

/-- Step 2 on all registers: phases, then `Ṽ` on each of the `2q` registers (work registers of the
`Ṽ`'s collected in `Fin q × Fin 2 → Wv`). -/
def step2Op (q N M : ℕ) (Vt : Matrix (Fin M × Wv) (Fin N) ℂ) :
    Matrix ((Fin q × Fin 2 → Fin M × Wv) × Wk) (OccRegs q N × Wk) ℂ :=
  Matrix.of fun p p' =>
    if p.2 = p'.2 then ∏ r, Vt (p.1 r) (p'.1 r) * phaseP r.2 (p'.1 r) else 0

/-- Outcome probability of the grid record `ω` of the implemented steps 1-2 (`M̃`) on input `X`. -/
def implProb (t q N M : ℕ) (Bt : Matrix (OccRegs q N × Wk) (Fin t → Fin q) ℂ)
    (Vt : Matrix (Fin M × Wv) (Fin N) ℂ) (X : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ)
    (ω : Fin q × Fin 2 → Fin M) : ℂ :=
  let S := step2Op (Wk := Wk) q N M Vt * Bt
  let Y := S * X * Sᴴ
  ∑ wv : Fin q × Fin 2 → Wv, ∑ wk : Wk, Y (fun r => (ω r, wv r), wk) (fun r => (ω r, wv r), wk)

/-- The cell of the grid record `ω`: `Re α_i ∈ I_{ω(i,0)}`, `Im α_i ∈ I_{ω(i,1)}`. -/
def recordCell (q M : ℕ) (ω : Fin q × Fin 2 → Fin M) : Set (Fin q → ℂ) :=
  {α | ∀ i, (α i).re ∈ gridCell M (ω (i, 0)) ∧ (α i).im ∈ gridCell M (ω (i, 1))}

/-- The overflow event `⊥`: some quadrature lies outside every cell. -/
def overflowSet (q M : ℕ) : Set (Fin q → ℂ) := (⋃ ω, recordCell q M ω)ᶜ

/-- `M_het,bin` as a quantum-to-classical map with outcomes `G_M^{2q} ∪ {⊥}` (`none` is `⊥`):
`X ↦ Σ_o Tr[X E_{t,q}(cell o)] |o⟩⟨o|`. -/
def hetBinQC (t q M : ℕ) (X : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) :
    Matrix (Option (Fin q × Fin 2 → Fin M)) (Option (Fin q × Fin 2 → Fin M)) ℂ :=
  Matrix.diagonal fun o =>
    match o with
    | none => (X * hetOp t q (overflowSet q M)).trace
    | some ω => (X * hetOp t q (recordCell q M ω)).trace

/-- `M̃` (steps 1-2) as a quantum-to-classical map with the same outcome alphabet (it never outputs
`⊥`). -/
def implQC (t q N M : ℕ) (Bt : Matrix (OccRegs q N × Wk) (Fin t → Fin q) ℂ)
    (Vt : Matrix (Fin M × Wv) (Fin N) ℂ) (X : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) :
    Matrix (Option (Fin q × Fin 2 → Fin M)) (Option (Fin q × Fin 2 → Fin M)) ℂ :=
  Matrix.diagonal fun o =>
    match o with
    | none => 0
    | some ω => implProb t q N M Bt Vt X ω

/-- Step 3 (Eq. (306)): `û = z/‖z‖₂` with `z_i = j_i + i k_i` from the grid record; an arbitrary
fixed unit vector (`e₀`) when `z = 0` or on `⊥`. -/
def gridDirection {q M : ℕ} (o : Option (Fin q × Fin 2 → Fin M)) : Fin q → ℂ :=
  let e0 : Fin q → ℂ := fun i => if (i : ℕ) = 0 then 1 else 0
  match o with
  | none => e0
  | some ω =>
    let z : Fin q → ℂ := fun i => (gridIdx (ω (i, 0)) : ℂ) + (gridIdx (ω (i, 1)) : ℂ) * Complex.I
    if vnorm z = 0 then e0 else ((vnorm z : ℂ)⁻¹) • z

/-- The law of the protocol output `û` of steps 1-3 on the input `ρ`. -/
def implDirLaw (t q N M : ℕ) (Bt : Matrix (OccRegs q N × Wk) (Fin t → Fin q) ℂ)
    (Vt : Matrix (Fin M × Wv) (Fin N) ℂ) (ρ : Matrix (Fin t → Fin q) (Fin t → Fin q) ℂ) :
    Measure (Fin q → ℂ) :=
  ∑ ω : Fin q × Fin 2 → Fin M,
    ENNReal.ofReal (implProb t q N M Bt Vt ρ ω).re • Measure.dirac (gridDirection (some ω))

/-- The QHT accuracy hypothesis (Eq. (328)) for one register:
`‖(J_M ⊗ 1)Ṽ - V_t ⊗ |0⟩_work‖_{op, E_t} ≤ a`, i.e. for every `c ∈ E_t = span{|0⟩, …, |t⟩}` the
`L²(ℝ; work)` distance between `x ↦ h^{-1/2}(Ṽc)(j(x), ·)` (on the cell `I_j`, `0` off the grid)
and `x ↦ (Σ_n c_n φ_n(x)) |v₀⟩` is at most `a ‖c‖₂`. -/
def QHTAccurate (t N M : ℕ) (Vt : Matrix (Fin M × Wv) (Fin N) ℂ) (v₀ : Wv) (a : ℝ) : Prop :=
  ∀ c : Fin N → ℂ, (∀ n : Fin N, t < (n : ℕ) → c n = 0) →
    ∫⁻ x : ℝ, ∑ wv : Wv, ENNReal.ofReal (Complex.normSq
      ((if h : ∃ j : Fin M, x ∈ gridCell M j then
          ((Real.sqrt (gridH M))⁻¹ : ℂ) * (Vt *ᵥ c) (h.choose, wv) else 0) -
        (if wv = v₀ then ∑ n : Fin N, c n * hermiteFn n x else 0)))
      ≤ ENNReal.ofReal (a ^ 2 * ∑ n, Complex.normSq (c n))

end Steps

section Readout

/-- Two's complement value of the bits `c(off), …, c(off + B - 1)` of ancilla wires
(`0` beyond the last wire). -/
def signedRead {a : ℕ} (c : Fin a → Fin 2) (off B : ℕ) : ℤ :=
  let bit : ℕ → ℤ := fun p => if h : off + p < a then ((c ⟨off + p, h⟩ : ℕ) : ℤ) else 0
  (∑ p ∈ Finset.range (B - 1), bit p * 2 ^ p) - bit (B - 1) * 2 ^ (B - 1)

/-- The discretized unit vector output of a qubit circuit: `û = z/‖z‖₂` with `Re z_i`, `Im z_i`
read as `B`-bit two's complement integers from the ancilla wires `[(2i)B, (2i+1)B)` and
`[(2i+1)B, (2i+2)B)`; `e₀` when `z = 0`. -/
def decodeGridVec (q B : ℕ) {a : ℕ} (c : Fin a → Fin 2) : Fin q → ℂ :=
  let z : Fin q → ℂ := fun i =>
    (signedRead c (2 * i * B) B : ℂ) + (signedRead c ((2 * i + 1) * B) B : ℂ) * Complex.I
  if vnorm z = 0 then (fun i => if (i : ℕ) = 0 then 1 else 0) else ((vnorm z : ℂ)⁻¹) • z

/-- The ideal coherent occupation encoder of Prop. 20 on qubits: `|w⟩ ⊗ |0⟩ ↦ Σ_n B_{nw}
|0⟩_input ⊗ |n₁⟩ ⋯ |n_q⟩ ⊗ |0⟩_work`, occupation register `i` on the ancilla wires
`[i b, (i+1) b)`, `b = ⌈log₂(t+1)⌉`, all other wires `|0⟩`. -/
def occEncoderIdeal (t q a : ℕ) :
    Matrix ((Fin t × Fin (Nat.clog 2 q)) ⊕ Fin a → Fin 2) (Fin t → Fin q) ℂ :=
  let b := Nat.clog 2 (t + 1)
  let cfg : Occ t (Fin q) → ((Fin t × Fin (Nat.clog 2 q)) ⊕ Fin a → Fin 2) := fun n =>
    Sum.elim (zeroCfg _) fun w =>
      if h : (w : ℕ) < q * b then binDigits b (n.1 ⟨(w : ℕ) / b, by
        rcases Nat.eq_zero_or_pos b with hb | hb
        · simp [hb] at h
        · exact (Nat.div_lt_iff_lt_mul hb).mpr h⟩) ⟨(w : ℕ) % b, Nat.mod_lt _ (by
          rcases Nat.eq_zero_or_pos b with hb | hb
          · simp [hb] at h
          · exact hb)⟩ else 0
  Matrix.of fun c w => ∑ n : Occ t (Fin q), if c = cfg n then Bocc t (Fin q) n w else 0

end Readout

end CovariantLearning


