-- Prove2me | Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
-- name    : DepthOneCSS_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:05:58.406481+00:00
-- url     : https://prove2.me/theorems/7e7db8fa-2907-5c80-8f8e-feaa7a73e822
-- title:
--   Pauli operators, code spaces, diagonal and X-diagonal gates, parity rotations $T(L)$, $\sqrt X(L)$, logical action up to phase, Knill–Laflamme conditions
-- statement:
--   Operators on qubits $\iota$ are complex matrices indexed by basis strings $x\in\mathbb F_2^\iota$. $X(a)|y\rangle=|y+a\rangle$, $Z(b)|x\rangle=(-1)^{b\cdot x}|x\rangle$. The **code space** of a CSS code is the common $+1$ eigenspace of $X(g)$, $g\in S_X$, and $Z(h)$, $h\in S_Z$. Diagonal gates $\mathrm{diag}(e^{i\varphi(x)})$; gates diagonal in the X basis $H^{\otimes n}\mathrm{diag}(e^{i\varphi})H^{\otimes n}$; basis permutations $|y\rangle\mapsto|f(y)\rangle$. Parity rotations (Eq. (3)): $T(L)=e^{-i\pi Z(L)/8}$ (phase $e^{\mp i\pi/8}$ by the parity of $x$ on $L$) and $\sqrt X(L)=e^{-i\pi X(L)/4}=(I-iX(L))/\sqrt2$. The logical basis state $|\bar\lambda\rangle$ for logical X supports $\bar x_j$ is the uniform superposition over the coset $\sum_j\lambda_j\bar x_j+S_X$ (unnormalized); $U$ **implements** $\bar U$ up to a global phase when $U|\bar\lambda\rangle=c\sum_\mu\bar U_{\mu\lambda}|\bar\mu\rangle$ with $|c|=1$ for all $\lambda$. An operator is **supported on** $A$ when it equals $O_A\otimes I$. An error set satisfies the **Knill–Laflamme conditions** when $\langle\psi|E^\dagger F|\varphi\rangle=c_{E,F}\langle\psi|\varphi\rangle$ for all code vectors and $E,F$ in the set; the error sets used are all operators supported on at most $s$ parts of a partition, or on at most $w$ qubits. Also: depth-one layers on a partition (tensor products over parts), $A\otimes I$, $\psi\otimes\chi$, $|+\rangle^{\otimes r}$, and the single-qubit gates $T^\dagger$, $S^\dagger$, $\sqrt X^\dagger=(I+iX)/\sqrt2$, $H$, $CNOT(j\to k)$, a gate on one qubit.
--
--   **Formalization Note** Encoding notes: qubits are finite types; a set of qubits is its indicator vector in 𝔽₂^qubits; distances are ℕ∞-valued with ∞ for an empty minimum.
-- source:
--   Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Sec. II p. 3 (Eq. (3)); Sec. IV pp. 6-8; Appendix A 4 p. 15

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode

set_option autoImplicit false

/-!
Operators on `n` qubits (Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Sec. II, p. 3;
Sec. IV, pp. 6-8; Appendix A 4, p. 15).

The Hilbert space of the qubits `ι` is `ℂ^{𝔽₂^ι}`: vectors are functions `BVec ι → ℂ` and
operators are complex matrices indexed by computational basis strings `x ∈ 𝔽₂^ι`.
-/

namespace DepthOneCSS

open Finset Matrix Complex

/-- State vectors on the qubits `ι` (computational basis indexed by `𝔽₂^ι`). -/
abbrev Vec (ι : Type*) := BVec ι → ℂ

/-- Operators on the qubits `ι`. -/
abbrev Op (ι : Type*) := Matrix (BVec ι) (BVec ι) ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `X(a) = ∏_{q ∈ a} X_q`: `|y⟩ ↦ |y + a⟩`. -/
def pauliX (a : BVec ι) : Op ι := Matrix.of fun x y => if x = y + a then 1 else 0

/-- `Z(b) = ∏_{q ∈ b} Z_q`: `|x⟩ ↦ (-1)^{b·x} |x⟩`. -/
def pauliZ (b : BVec ι) : Op ι := Matrix.diagonal fun x => (-1 : ℂ) ^ (b ⬝ᵥ x).val

/-- The basis-state permutation `|y⟩ ↦ |f y⟩` (a CNOT circuit acts this way). -/
def permOp (f : BVec ι → BVec ι) : Op ι := Matrix.of fun x y => if x = f y then 1 else 0

/-- A diagonal gate with phase `e^{i φ(x)}` on the basis state `|x⟩`. -/
noncomputable def diagPhase (φ : BVec ι → ℝ) : Op ι :=
  Matrix.diagonal fun x => Complex.exp ((φ x : ℂ) * I)

/-- `H^{⊗ι}`: `⟨x|H^{⊗n}|y⟩ = 2^{-n/2} (-1)^{x·y}`. -/
noncomputable def hadamardAll : Op ι :=
  Matrix.of fun x y => (((Real.sqrt 2)⁻¹ ^ Fintype.card ι : ℝ) : ℂ) * (-1 : ℂ) ^ (x ⬝ᵥ y).val

/-- A gate diagonal in the X basis, with phase `e^{i φ(z)}` on the X-basis state `|z⟩_X`
(`= H^{⊗n} |z⟩`). -/
noncomputable def xDiagPhase (φ : BVec ι → ℝ) : Op ι := hadamardAll * diagPhase φ * hadamardAll

/-- The parity of the bits of `x` on the set `L`. -/
def parity (L : Finset ι) (x : BVec ι) : ZMod 2 := ∑ i ∈ L, x i

/-- The parity rotation `T(L) = e^{-iπ Z(L)/8}` of Eq. (3) (`Z(L)` has eigenvalue
`(-1)^{parity}` on `|x⟩`). -/
noncomputable def tParity (L : Finset ι) : Op ι :=
  Matrix.diagonal fun x =>
    Complex.exp (-(((Real.pi / 8 : ℝ) : ℂ)) * I * (if parity L x = 0 then 1 else -1))

/-- `√X(L) = e^{-iπ X(L)/4} = (I − i X(L))/√2` of Eq. (3) (`X(L)² = I`). -/
noncomputable def sqrtXParity (L : Finset ι) : Op ι :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 - I • pauliX (ind L))

/-- The X-type Pauli `X(a)` and Z-type Pauli `Z(b)` commute or anticommute according to the
parity of `a · b`; this is the product `X(a) Z(b)`. -/
def pauliXZ (a b : BVec ι) : Op ι := pauliX a * pauliZ b

/-- The code space of a positive CSS code: the common `+1` eigenspace of every `X(g)`,
`g ∈ S_X`, and every `Z(h)`, `h ∈ S_Z`. -/
noncomputable def codeSpace (C : CSSCode ι) : Submodule ℂ (Vec ι) :=
  (⨅ g ∈ C.SX, LinearMap.ker ((pauliX g).mulVecLin - LinearMap.id)) ⊓
    (⨅ h ∈ C.SZ, LinearMap.ker ((pauliZ h).mulVecLin - LinearMap.id))

/-- `U` preserves the code space of `C`. -/
def PreservesCode (C : CSSCode ι) (U : Op ι) : Prop :=
  ∀ ψ ∈ codeSpace C, U *ᵥ ψ ∈ codeSpace C

/-- The (unnormalized) logical basis state `|λ̄⟩` of a CSS code for chosen logical X supports
`xbar j`: the uniform superposition of the basis strings in the coset
`∑_j λ_j xbar_j + S_X`. -/
noncomputable def logicalState {τ : Type*} [Fintype τ] (C : CSSCode ι) (xbar : τ → BVec ι)
    (lam : τ → ZMod 2) : Vec ι :=
  open Classical in fun x => if x - ∑ j, lam j • xbar j ∈ C.SX then 1 else 0

/-- `U` implements the logical gate `Ū` (a matrix on the logical basis strings `𝔽₂^τ`) up to a
global phase, in the logical basis fixed by `xbar`: `U |λ̄⟩ = c ∑_μ Ū_{μλ} |μ̄⟩` with `|c| = 1`
for every `λ`. -/
def ImplementsUpToPhase {τ : Type*} [Fintype τ] [DecidableEq τ] (C : CSSCode ι)
    (xbar : τ → BVec ι) (U : Op ι) (Ubar : Matrix (BVec τ) (BVec τ) ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ lam : BVec τ,
    U *ᵥ logicalState C xbar lam = c • ∑ mu, Ubar mu lam • logicalState C xbar mu

/-- The operator `O` acts only on the qubits of `A`: `O = O_A ⊗ I` for an operator `O_A` on
`A`. -/
def SupportedOn (A : Finset ι) (O : Op ι) : Prop :=
  ∃ OA : Matrix ({i // i ∈ A} → ZMod 2) ({i // i ∈ A} → ZMod 2) ℂ, ∀ x y : BVec ι,
    O x y = if (∀ i, i ∉ A → x i = y i) then OA (fun i => x i.1) (fun i => y i.1) else 0

/-- Knill–Laflamme conditions for the error set `errs` on the code space of `C`:
`P E† F P = c_{E,F} P` for all `E, F ∈ errs`, written with matrix elements between code
vectors. -/
def KLCorrectable (C : CSSCode ι) (errs : Set (Op ι)) : Prop :=
  ∀ E ∈ errs, ∀ F ∈ errs, ∃ c : ℂ, ∀ ψ ∈ codeSpace C, ∀ φ ∈ codeSpace C,
    star ψ ⬝ᵥ ((Eᴴ * F) *ᵥ φ) = c * (star ψ ⬝ᵥ φ)

/-- Arbitrary faults on at most `s` parts of the partition `B`: all operators supported on the
union of at most `s` parts. -/
def errorsOnParts {β : Type*} [DecidableEq β] (B : ι → β) (s : ℕ) : Set (Op ι) :=
  {E | ∃ T : Finset β, T.card ≤ s ∧ SupportedOn (univ.filter fun i => B i ∈ T) E}

/-- Arbitrary errors on at most `w` qubits. -/
def errorsOfWeight (w : ℕ) : Set (Op ι) :=
  {E | ∃ A : Finset ι, A.card ≤ w ∧ SupportedOn A E}

/-- A depth-one layer on the partition `B`: the tensor product over the parts `c` of an
operator `U c` on the qubits of part `c`. -/
def partLayer {β : Type*} [Fintype β] [DecidableEq β] (B : ι → β)
    (U : (c : β) → Matrix ({i // B i = c} → ZMod 2) ({i // B i = c} → ZMod 2) ℂ) : Op ι :=
  Matrix.of fun x y => ∏ c : β, U c (fun i => x i.1) (fun i => y i.1)

section Tensor

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

/-- `A ⊗ I`: the operator `A` on the first factor `σ` and the identity on `κ`. -/
def onLeft (A : Op σ) : Op (σ ⊕ κ) :=
  Matrix.of fun x y =>
    if (fun q => x (Sum.inr q)) = (fun q => y (Sum.inr q)) then
      A (fun i => x (Sum.inl i)) (fun i => y (Sum.inl i)) else 0

/-- `I ⊗ A`. -/
def onRight (A : Op κ) : Op (σ ⊕ κ) :=
  Matrix.of fun x y =>
    if (fun i => x (Sum.inl i)) = (fun i => y (Sum.inl i)) then
      A (fun q => x (Sum.inr q)) (fun q => y (Sum.inr q)) else 0

/-- `ψ ⊗ φ`. -/
def tensorVec (ψ : Vec σ) (φ : Vec κ) : Vec (σ ⊕ κ) :=
  fun x => ψ (fun i => x (Sum.inl i)) * φ (fun q => x (Sum.inr q))

/-- The all-plus state `|+⟩^{⊗κ}` (unnormalized): the code vector of the all-plus kernel. -/
def plusState : Vec κ := fun _ => 1

end Tensor

/-- Single-qubit gates (indexed by the bit `ZMod 2`). -/
abbrev Gate1 := Matrix (ZMod 2) (ZMod 2) ℂ

/-- `T† = diag(1, e^{-iπ/4})`. -/
noncomputable def tDagGate : Gate1 :=
  Matrix.diagonal fun a => if a = 0 then 1 else Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ)) * I)

/-- `S† = diag(1, -i)`. -/
noncomputable def sDagGate : Gate1 := Matrix.diagonal fun a => if a = 0 then 1 else -I

/-- `√X† = e^{iπX/4} = (I + iX)/√2`. -/
noncomputable def sqrtXDagGate : Gate1 :=
  Matrix.of fun a b => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if a = b then 1 else I)

/-- Hadamard `H = (1/√2) [[1, 1], [1, -1]]`. -/
noncomputable def hadGate : Gate1 :=
  Matrix.of fun a b => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1 : ℂ) ^ (a * b).val

/-- A single-qubit gate `g` on qubit `j` of the qubits `τ`. -/
def onQubit {τ : Type*} [Fintype τ] [DecidableEq τ] (j : τ) (g : Gate1) : Matrix (BVec τ) (BVec τ) ℂ :=
  Matrix.of fun x y => if (∀ k, k ≠ j → x k = y k) then g (x j) (y j) else 0

/-- `CNOT(j → k)` on the qubits `τ`: `|x⟩ ↦ |x + x_j e_k⟩`. -/
def cnotGate {τ : Type*} [Fintype τ] [DecidableEq τ] (j k : τ) : Matrix (BVec τ) (BVec τ) ℂ :=
  permOp fun x => Function.update x k (x k + x j)

end DepthOneCSS


