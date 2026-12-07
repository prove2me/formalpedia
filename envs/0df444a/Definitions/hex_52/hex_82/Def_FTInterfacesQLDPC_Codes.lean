-- Prove2me | Definitions.hex_52.hex_82.Def_FTInterfacesQLDPC_Codes
-- name    : FTInterfacesQLDPC_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:58.919495+00:00
-- url     : https://prove2.me/theorems/5282c5d3-fe35-567c-9a0a-6dd91a6dbb35
-- title:
--   CSS subsystem codes, stabilizer-reduced weight, encoding channels and QLDPC code families
-- statement:
--   Codes, encodings and the standing assumptions on the code family (Sections 2.2 and 3.1).
--
--   **CSS subsystem codes.** A CSS code on $n$ qubits has parity-check matrices $H_X$ (rows: the $X$-type stabilizer generators, whose span is $C_X^\perp$) and $H_Z$ (rows: the $Z$-type generators) over $\mathbb F_2$ with $H_XH_Z^\top=0$. Representatives $g_1,\dots,g_{m+g}\in\ker H_Z$ of a basis of $\ker H_Z/C_X^\perp$ (the rows of $G_q$ in eq. (7)) fix the logical basis
--   $$\bar V\,|u\rangle=\frac1{\sqrt{|C_X^\perp|}}\sum_{y\in C_X^\perp}|G_q^\top u+y\rangle .$$
--   The first $m$ logical qubits are protected, the last $g$ are gauge qubits; no gauge fixing is done. The encoding channel of the subsystem code is $\mathcal E_{\eta}(\rho)=\bar V(\rho\otimes\eta)\bar V^\dagger$ for a gauge state $\eta$ (eq. (49)).
--
--   **Stabilizer-reduced weight (Definitions 6–8).** For a Pauli error $X^{e_X}Z^{e_Z}$, $|e|_{\rm red}=\max(|e_X|_{\rm red},|e_Z|_{\rm red})$ where $|e_X|_{\rm red}$ is the least Hamming weight in $e_X+C_X^\perp$ and $|e_Z|_{\rm red}$ the least in $e_Z+C_Z^\perp$. An operator $E$ on a code block and an auxiliary system is expanded as $E=\sum_{a,b}X^aZ^b\otimes E_{a,b}$; $|E|_{\rm red}\le t$ if $|(a,b)|_{\rm red}\le t$ whenever $E_{a,b}\ne0$. A channel has $|\mathcal N|_{\rm red}\le t$ with respect to a block if some Kraus representation has all Kraus operators of reduced weight at most $t$; for several blocks the condition is imposed block by block, the other blocks being part of the auxiliary system.
--
--   **Distance.** The subsystem code has distance at least $t$ if every Pauli commuting with all checks and acting non-trivially on the protected qubits has weight at least $t$ (for $g=0$ this is eq. (9)).
--
--   **Code families (Section 3.1).** A family $C_r$, $r\ge1$, is QLDPC if all rows and columns of $H_X,H_Z$ have weight bounded uniformly in $r$ (Definition 20). The standing assumptions are: $C_1$ is the trivial code ($n_1=m_1=1$), and for constants $\alpha,\beta\in(0,1]$,
--   $$m_r\ge\alpha n_r\ (44),\qquad m_r=2m_{r-1}\ (45),\qquad d^{(r)}_{\min}\ge\beta n_r\ (46).$$
--   An *efficient decoder* outputs, from the syndromes $H_Ze_X$ and $H_Xe_Z$, a valid correction for every Pauli error of reduced weight at most $\tfrac\beta2n_r-1$, and is computed by Boolean circuits of size polynomial in $n_r$.
--
--   **Formalization Note** Bits are elements of $\mathbb Z/2$. A valid correction leaves a residual that commutes with the checks and acts trivially on the protected qubits. Boolean circuits are straight-line programs over AND, XOR, NOT and the constant 1.
-- source:
--   arXiv:2602.16948v2, Section 2.2, pp. 8-11 (eqs. (7)-(11), Definitions 6-8); Section 3.1, pp. 18-19 (Definition 20, eqs. (44)-(49), decoder)

import Mathlib
import Definitions.hex_79.hex_46.Def_FTInterfacesQLDPC_Channels

/-!
# CSS subsystem codes, stabilizer-reduced weight, encoding channels, QLDPC code families

Christandl, Fawzi, Goswami, *Fault-tolerant interfaces for quantum LDPC codes*,
arXiv:2602.16948v2, Section 2.2 (pp. 8–11: CSS codes, eqs. (7)–(9), subsystem codes,
Definitions 6–8), Section 3.1 (pp. 18–19: Definition 20, eqs. (44)–(49), the efficient decoder).

Conventions.
* Bits are `ZMod 2`. A CSS code on `n` qubits has check matrices `HX` (rows = the `X`-type
  stabilizer generators, rowspace `C_X^⊥`) and `HZ` (rows = the `Z`-type generators). The syndrome
  of the Pauli error `X^{e_X} Z^{e_Z}` is `(HX e_Z, HZ e_X)`.
* The logical basis is fixed by representatives of a basis of `ker HZ / rowspace HX` (the rows of
  `G_q` in eq. (7)); the first `m` are the protected logical qubits of the subsystem code, the last
  `g` its gauge qubits. The stabilizer code `C̄` encodes `m + g` qubits; the subsystem code `C`
  protects `m` of them (no gauge fixing: same checks).
-/

namespace FTInterfacesQLDPC

open Matrix
open scoped ComplexOrder

/-- Hamming weight of a bit vector. -/
def hw {n : ℕ} (v : Fin n → ZMod 2) : ℕ := (Finset.univ.filter fun j => v j ≠ 0).card

/-- A CSS stabilizer code on `n` qubits, viewed as a subsystem code with `m` protected logical
qubits and `g` gauge qubits (`m + g` = number of logical qubits of the stabilizer code). -/
structure SubsystemCSS (n : ℕ) where
  /-- number of `X`-type check rows -/
  rx : ℕ
  /-- number of `Z`-type check rows -/
  rz : ℕ
  /-- `X`-type parity-check matrix -/
  HX : Matrix (Fin rx) (Fin n) (ZMod 2)
  /-- `Z`-type parity-check matrix -/
  HZ : Matrix (Fin rz) (Fin n) (ZMod 2)
  /-- number of protected logical qubits -/
  m : ℕ
  /-- number of gauge qubits -/
  g : ℕ
  /-- logical `X` representatives of the protected qubits (rows of `G_q`) -/
  LX : Fin m → Fin n → ZMod 2
  /-- logical `X` representatives of the gauge qubits (rows of `G_q`) -/
  GX : Fin g → Fin n → ZMod 2
  /-- the generators commute: `HX HZᵀ = 0` -/
  comm : HX * HZᵀ = 0
  /-- logical representatives lie in `C_Z = ker HZ` -/
  LX_ker : ∀ j, HZ *ᵥ LX j = 0
  /-- logical representatives lie in `C_Z = ker HZ` -/
  GX_ker : ∀ k, HZ *ᵥ GX k = 0
  /-- they span `ker HZ` modulo `rowspace HX` -/
  log_span : ∀ v, HZ *ᵥ v = 0 → ∃ (u : Fin m → ZMod 2) (w : Fin g → ZMod 2),
    v - (∑ j, u j • LX j + ∑ k, w k • GX k) ∈ Submodule.span (ZMod 2) (Set.range HX)
  /-- and are independent modulo `rowspace HX` -/
  log_indep : ∀ (u : Fin m → ZMod 2) (w : Fin g → ZMod 2),
    ∑ j, u j • LX j + ∑ k, w k • GX k ∈ Submodule.span (ZMod 2) (Set.range HX) → u = 0 ∧ w = 0

namespace SubsystemCSS

variable {n : ℕ} (C : SubsystemCSS n)

/-- `C_X^⊥ = rowspace HX`: the `X`-type stabilizers. -/
def stabX : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range C.HX)

/-- `C_Z^⊥ = rowspace HZ`: the `Z`-type stabilizers. -/
def stabZ : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range C.HZ)

/-- The logical-`X` representative `G_qᵀ (u, w)` of the logical basis string `(u, w)`. -/
def logVec (u : Fin C.m → ZMod 2) (w : Fin C.g → ZMod 2) : Fin n → ZMod 2 :=
  ∑ j, u j • C.LX j + ∑ k, w k • C.GX k

open Classical in
/-- Eqs. (7)–(8): the encoding isometry `V̄ |u, w⟩ = |C_X^⊥|^{-1/2} Σ_{y ∈ C_X^⊥} |G_qᵀ(u,w) + y⟩` of
the stabilizer code, with the logical register split into protected (`u`) and gauge (`w`)
qubits. -/
noncomputable def encIso : Matrix (Qb (Fin n)) (Qb (Fin C.m) × Qb (Fin C.g)) ℂ :=
  Matrix.of fun x uw =>
    if x - C.logVec uw.1 uw.2 ∈ C.stabX then ((Real.sqrt (Nat.card C.stabX) : ℝ) : ℂ)⁻¹ else 0

/-- Eq. (49): the encoding channel `E_{η}(ρ) = V̄ (ρ ⊗ η) V̄†` of the subsystem code, for a state
`η` of the gauge qubits. -/
noncomputable def enc (η : Matrix (Qb (Fin C.g)) (Qb (Fin C.g)) ℂ) :
    Chan (Qb (Fin C.m)) (Qb (Fin n)) :=
  fun ρ => C.encIso * Matrix.kroneckerMap (· * ·) ρ η * C.encIsoᴴ

/-- Minimum Hamming weight in the coset `a + V` (`a` itself is in it, so the set is nonempty). -/
noncomputable def cosetMinWeight (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2) :
    ℕ :=
  sInf {w | ∃ a', a' - a ∈ V ∧ w = hw a'}

/-- **Definition 6**: stabilizer-reduced weight `|e|_red = max(|e_X|_red, |e_Z|_red)` of the Pauli
error `X^{e_X} Z^{e_Z}`, minimizing the weight of each part over its stabilizer coset. -/
noncomputable def redWeight (eX eZ : Fin n → ZMod 2) : ℕ :=
  max (cosetMinWeight C.stabX eX) (cosetMinWeight C.stabZ eZ)

end SubsystemCSS

/-- The `n`-qubit Pauli operator `X^a Z^b`: `(X^a Z^b)_{x,y} = [x = y + a] (-1)^{b·y}`. -/
def pauliXZ {n : ℕ} (a b : Fin n → ZMod 2) : Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ :=
  Matrix.of fun x y => if x = y + a then (-1 : ℂ) ^ (ZMod.val (b ⬝ᵥ y)) else 0

/-- Eq. (11): the coefficient operator `E_{a,b} = 2^{-n} Tr_block[E (1 ⊗ (X^a Z^b)†)]` on the
auxiliary system `X` in the Pauli expansion `E = Σ_{a,b} (X^a Z^b) ⊗ E_{a,b}` of an operator on a
code block (first factor) and an auxiliary system. -/
noncomputable def pauliCoeff {n : ℕ} {X : Type} [Fintype X]
    (E : Matrix (Qb (Fin n) × X) (Qb (Fin n) × X) ℂ) (a b : Fin n → ZMod 2) : Matrix X X ℂ :=
  Matrix.of fun u u' => ((2 : ℂ) ^ n)⁻¹ * ∑ x, ∑ y, E (x, u) (y, u') * pauliXZ a b x y

/-- **Definition 7**: the stabilizer-reduced weight of an operator on a code block and an auxiliary
system is at most `t`: every Pauli `X^a Z^b` with nonzero coefficient has `|(a, b)|_red ≤ t`. -/
def OpRedWeightLE {n : ℕ} (C : SubsystemCSS n) {X : Type} [Fintype X]
    (E : Matrix (Qb (Fin n) × X) (Qb (Fin n) × X) ℂ) (t : ℝ) : Prop :=
  ∀ a b, pauliCoeff E a b ≠ 0 → (C.redWeight a b : ℝ) ≤ t

/-- **Definition 8**, with respect to one code block: the channel `N` on a system `Y`, presented
as `Y ≃ (code block) × (rest)` by `e`, has `|N|_red ≤ t`: some normalized Kraus representation has
all Kraus operators of reduced weight at most `t`. -/
def ChanRedWeightLE {n : ℕ} (C : SubsystemCSS n) {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq Y] (e : Y ≃ Qb (Fin n) × X) (t : ℝ) (N : Chan Y Y) : Prop :=
  ∃ (k : ℕ) (K : Fin k → Matrix Y Y ℂ), IsKrausNormalized K ∧ N = krausMap K ∧
    ∀ i, OpRedWeightLE C ((K i).submatrix e.symm e.symm) t

/-! ### Block registers -/

/-- Functions on a one-point subtype. -/
def funEqEquiv {S β : Type} (s₀ : S) : ({s // s = s₀} → β) ≃ β where
  toFun f := f ⟨s₀, rfl⟩
  invFun b := fun _ => b
  left_inv f := funext fun ⟨s, h⟩ => by subst h; rfl
  right_inv _ := rfl

/-- Block `s₀` of the uniform block register `S × Fin n` versus everything else:
`Qb (S × Fin n) × R ≃ Qb (Fin n) × ((other blocks) × R)`. -/
def unifBlockEquiv {S : Type} [DecidableEq S] (n : ℕ) (R : Type) (s₀ : S) :
    Qb (S × Fin n) × R ≃ Qb (Fin n) × (({s // ¬ s = s₀} → Qb (Fin n)) × R) :=
  ((((Equiv.curry S (Fin n) (ZMod 2)).trans
      (Equiv.piEquivPiSubtypeProd (fun s => s = s₀) (fun _ => Qb (Fin n)))).trans
      ((funEqEquiv s₀).prodCongr (Equiv.refl _))).prodCongr (Equiv.refl R)).trans
    (Equiv.prodAssoc _ _ _)

/-- The channel `N` on `h` (or `|S|`) blocks of the code `C` and a reference has stabilizer-reduced
weight at most `t` with respect to each block (Definition 8 applied block by block, the other blocks
being part of the reference). -/
def UnifRedWeightLE {n : ℕ} (C : SubsystemCSS n) {S R : Type} [Fintype S] [DecidableEq S]
    [Fintype R] [DecidableEq R] (t : ℝ) (N : Chan (Qb (S × Fin n) × R) (Qb (S × Fin n) × R)) :
    Prop :=
  ∀ s : S, ChanRedWeightLE C (unifBlockEquiv n R s) t N

/-- Block `s₀` of the left part of the register `(S₁ × Fin n₁) ⊕ (S₂ × Fin n₂)`. -/
def sumBlockEquivL {S₁ S₂ : Type} [DecidableEq S₁] (n₁ n₂ : ℕ) (R : Type) (s₀ : S₁) :
    Qb ((S₁ × Fin n₁) ⊕ (S₂ × Fin n₂)) × R ≃
      Qb (Fin n₁) × (({s // ¬ s = s₀} → Qb (Fin n₁)) × (Qb (S₂ × Fin n₂) × R)) :=
  (sumRefEquiv _ _ R).trans (unifBlockEquiv n₁ _ s₀)

/-- Block `s₀` of the right part of the register `(S₁ × Fin n₁) ⊕ (S₂ × Fin n₂)`. -/
def sumBlockEquivR {S₁ S₂ : Type} [DecidableEq S₂] (n₁ n₂ : ℕ) (R : Type) (s₀ : S₂) :
    Qb ((S₁ × Fin n₁) ⊕ (S₂ × Fin n₂)) × R ≃
      Qb (Fin n₂) × (({s // ¬ s = s₀} → Qb (Fin n₂)) × (Qb (S₁ × Fin n₁) × R)) :=
  ((Equiv.arrowCongr (Equiv.sumComm _ _) (Equiv.refl (ZMod 2))).prodCongr (Equiv.refl R)).trans
    ((sumRefEquiv _ _ R).trans (unifBlockEquiv n₂ _ s₀))

/-- Reduced-weight control on a register with blocks of two codes: at most `t₁` relative to `C₁`
on every block `S₁ × Fin n₁` and at most `t₂` relative to `C₂` on every block `S₂ × Fin n₂`. -/
def SumRedWeightLE {n₁ n₂ : ℕ} (C₁ : SubsystemCSS n₁) (C₂ : SubsystemCSS n₂) {S₁ S₂ R : Type}
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] [Fintype R] [DecidableEq R]
    (t₁ t₂ : ℝ)
    (N : Chan (Qb ((S₁ × Fin n₁) ⊕ (S₂ × Fin n₂)) × R) (Qb ((S₁ × Fin n₁) ⊕ (S₂ × Fin n₂)) × R)) :
    Prop :=
  (∀ s, ChanRedWeightLE C₁ (sumBlockEquivL n₁ n₂ R s) t₁ N) ∧
    ∀ s, ChanRedWeightLE C₂ (sumBlockEquivR n₁ n₂ R s) t₂ N

/-- The encoding `⊗_s E_{η_s}` of `|S|` blocks of the code `C`, block `s` with gauge state
`η s`. -/
noncomputable def encBlocks {n : ℕ} (C : SubsystemCSS n) {S : Type} [Fintype S] [DecidableEq S]
    (η : S → Matrix (Qb (Fin C.g)) (Qb (Fin C.g)) ℂ) : Chan (Qb (S × Fin C.m)) (Qb (S × Fin n)) :=
  blocksChan fun s => C.enc (η s)

/-! ### Minimum distance (eq. (9), subsystem codes) -/

/-- The minimum distance of the subsystem code is at least `t`: every Pauli that commutes with all
the checks and acts non-trivially on the protected logical qubits has weight at least `t`. For CSS
codes this splits into the `X`-part (`u ∈ ker HZ` not in the span of `rowspace HX` and the gauge
`X`-representatives) and the `Z`-part (`v ∈ ker HX` anticommuting with some protected logical
`X`-representative); for `g = 0` this is eq. (9). -/
def SubsystemCSS.DistanceGE {n : ℕ} (C : SubsystemCSS n) (t : ℝ) : Prop :=
  (∀ u : Fin n → ZMod 2, C.HZ *ᵥ u = 0 →
      u ∉ Submodule.span (ZMod 2) (Set.range C.HX ∪ Set.range C.GX) → t ≤ hw u) ∧
    ∀ v : Fin n → ZMod 2, C.HX *ᵥ v = 0 → (∃ j, v ⬝ᵥ C.LX j ≠ 0) → t ≤ hw v

/-! ### Code families (Definition 20, Section 3.1) -/

/-- A family of codes `C_r`, `r = 1, 2, …` (the value at `r = 0` is unused). -/
structure CodeFamily where
  /-- block length `n_r` -/
  n : ℕ → ℕ
  /-- the code `C_r` -/
  code : ∀ r, SubsystemCSS (n r)

namespace CodeFamily

variable (F : CodeFamily)

/-- Number `m_r` of protected logical qubits of `C_r`. -/
def m (r : ℕ) : ℕ := (F.code r).m

/-- **Definition 20** (QLDPC, CSS form): the rows and columns of all check matrices have weight
bounded by a constant independent of `r`. -/
def IsQLDPC (F : CodeFamily) (P : ℕ → Prop) : Prop :=
  ∃ w : ℕ, ∀ r, P r →
    (∀ i, hw ((F.code r).HX i) ≤ w) ∧ (∀ i, hw ((F.code r).HZ i) ≤ w) ∧
    (∀ j, hw (fun i => (F.code r).HX i j) ≤ w) ∧ (∀ j, hw (fun i => (F.code r).HZ i j) ≤ w)

/-- **Section 3.1, eqs. (44)–(46)**: `C_r` (`r ≥ 1`) is a CSS QLDPC family, `C_1` is the trivial
code encoding one qubit in one qubit, and for constants `α, β ∈ (0, 1]`:
`m_r ≥ α n_r` (44), `m_r = 2 m_{r-1}` (45), `d_min^{(r)} ≥ β n_r` (46). -/
def IsStanding (α β : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 < β ∧ β ≤ 1 ∧ F.IsQLDPC (fun r => 1 ≤ r) ∧
    F.n 1 = 1 ∧ F.m 1 = 1 ∧ (F.code 1).g = 0 ∧
    (∀ r, 1 ≤ r → α * F.n r ≤ F.m r) ∧
    (∀ r, 2 ≤ r → F.m r = 2 * F.m (r - 1)) ∧
    ∀ r, 1 ≤ r → (F.code r).DistanceGE (β * F.n r)

end CodeFamily

/-! ### Efficient classical decoding -/

/-- A gate of a straight-line Boolean circuit; arguments are indices of earlier wires. -/
inductive BGate
  | and (i j : ℕ)
  | xor (i j : ℕ)
  | not (i : ℕ)
  | one

/-- Value of a gate on the values of the wires computed so far. -/
def BGate.eval (acc : List Bool) : BGate → Bool
  | .and i j => acc.getD i false && acc.getD j false
  | .xor i j => Bool.xor (acc.getD i false) (acc.getD j false)
  | .not i => !acc.getD i false
  | .one => true

/-- A straight-line Boolean circuit with `nin` inputs and `nout` outputs over `{AND, XOR, NOT, 1}`:
wire `k < nin` is input `k`, wire `nin + j` is gate `j`, outputs are selected wires. -/
structure BoolCircuit (nin nout : ℕ) where
  /-- the gates in order -/
  gates : List BGate
  /-- the output wires -/
  out : Fin nout → ℕ

/-- Evaluation of a Boolean circuit. -/
def BoolCircuit.eval {nin nout : ℕ} (B : BoolCircuit nin nout) (x : Fin nin → Bool) :
    Fin nout → Bool :=
  let vals := B.gates.foldl (fun acc g => acc ++ [g.eval acc]) (List.ofFn x)
  fun o => vals.getD (B.out o) false

/-- Bits as Booleans. -/
def toBool {k : ℕ} (v : Fin k → ZMod 2) : Fin k → Bool := fun i => decide (v i = 1)

/-- The Boolean circuit `B` computes the function `f` on bit vectors. -/
def BoolCircuit.Computes {nin nout : ℕ} (B : BoolCircuit nin nout)
    (f : (Fin nin → ZMod 2) → (Fin nout → ZMod 2)) : Prop :=
  ∀ x, B.eval (toBool x) = toBool (f x)

/-- The decoders `decX` (from the `Z`-check syndrome `HZ e_X` to an estimate of `e_X`) and `decZ`
(from `HX e_Z` to an estimate of `e_Z`) output a valid correction for every Pauli error of
stabilizer-reduced weight at most `t`: the residual error commutes with the checks and acts
trivially on the protected logical qubits. -/
def SubsystemCSS.IsValidDecoder {n : ℕ} (C : SubsystemCSS n) (t : ℝ)
    (decX : (Fin C.rz → ZMod 2) → (Fin n → ZMod 2))
    (decZ : (Fin C.rx → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∀ eX eZ : Fin n → ZMod 2, (C.redWeight eX eZ : ℝ) ≤ t →
    (eX + decX (C.HZ *ᵥ eX) ∈ Submodule.span (ZMod 2) (Set.range C.HX ∪ Set.range C.GX)) ∧
    C.HX *ᵥ (eZ + decZ (C.HX *ᵥ eZ)) = 0 ∧ ∀ j, (eZ + decZ (C.HX *ᵥ eZ)) ⬝ᵥ C.LX j = 0

/-- **Section 3.1** (p. 19): an efficient classical decoder correcting every Pauli error of
stabilizer-reduced weight at most `(β/2) n_r − 1`, computed by Boolean circuits of size polynomial
in `n_r`. -/
def CodeFamily.HasEfficientDecoder (F : CodeFamily) (β : ℝ) : Prop :=
  ∃ A k : ℕ, ∀ r, 1 ≤ r → ∃ decX decZ,
    (F.code r).IsValidDecoder (β / 2 * F.n r - 1) decX decZ ∧
    (∃ B : BoolCircuit (F.code r).rz (F.n r), B.gates.length ≤ A * F.n r ^ k + A ∧
      B.Computes decX) ∧
    ∃ B : BoolCircuit (F.code r).rx (F.n r), B.gates.length ≤ A * F.n r ^ k + A ∧
      B.Computes decZ

end FTInterfacesQLDPC


