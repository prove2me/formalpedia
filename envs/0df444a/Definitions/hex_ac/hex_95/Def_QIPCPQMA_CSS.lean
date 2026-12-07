-- Prove2me | Definitions.hex_ac.hex_95.Def_QIPCPQMA_CSS
-- name    : QIPCPQMA_CSS
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:20.253419+00:00
-- url     : https://prove2.me/theorems/ac95152a-6cf9-57b9-b37f-c77c60c3c296
-- title:
--   Pauli strings, CSS codes, canonical error representatives, encoding and decoding maps
-- statement:
--   States of $M$ qubits are vectors $\psi:\mathbb F_2^M\to\mathbb C$ in the computational basis.
--
--   1. **Pauli strings** (Definitions 2.5-2.6): $X(e)|y\rangle=|y+e\rangle$ and $Z(e)|y\rangle=(-1)^{e\cdot y}|y\rangle$.
--   2. **CSS code** (Definition 2.7): for $H_X\in\mathbb F_2^{c_X\times M}$, $H_Z\in\mathbb F_2^{c_Z\times M}$ with $H_XH_Z^{\top}=0$, $\mathrm{CSS}(H_X,H_Z)$ is the set of $\psi$ with $X(x)\psi=\psi$ for every row $x$ of $H_X$ and $Z(z)\psi=\psi$ for every row $z$ of $H_Z$. It has $k=\dim\ker H_X-\dim\mathrm{Im}\,H_Z^{\top}$ logical qubits.
--   3. **Distances** (Definitions 2.7-2.8): $d_{q,X}=\min\{|w|: w\in\ker H_X\setminus\mathrm{Im}\,H_Z^{\top}\}$, $d_{q,Z}=\min\{|w|: w\in\ker H_Z\setminus\mathrm{Im}\,H_X^{\top}\}$, $d_q=\min(d_{q,X},d_{q,Z})$; the minimum of an empty set is $\infty$.
--   4. **Weights** (Definition 2.13): $\mathrm{wt}(X(a)Z(b))=|a\vee b|$ and $\mathrm{wt}_{cent}(X(a)Z(b))=\min\{|(a+a')\vee(b+b')| : H_Xb'=0,\ H_Za'=0\}$.
--   5. **Canonical representatives** (Lemma 2.12): $\mathcal S$ contains, for each syndrome pair $(H_Xb,H_Za)$, the pair $(a,b)$ of minimum weight $|a\vee b|$ that is lexicographically smallest (compare $a$ first, then $b$; the first coordinate is the most significant).
--   6. **Logical bases** (Lemma 2.9): $F,G\in\mathbb F_2^{B\times M}$ with linearly independent rows, each $X(F_i)$ and $Z(G_j)$ commuting with every stabilizer generator, $X(F_i)Z(G_j)=(-1)^{1(i=j)}Z(G_j)X(F_i)$, and $FH_Z^{\top}=GH_X^{\top}=0$.
--   7. **Encoding** (Definition 2.10): $|\varphi_a\rangle=\prod_j\frac{I+(-1)^{a_j}Z(G_j)}2\prod_j\frac{I+X((H_X)_j)}2\prod_j\frac{I+Z((H_Z)_j)}2|+\rangle^{\otimes M}$ and $E_q|a\rangle=|\varphi_a\rangle/\||\varphi_a\rangle\|$.
--   8. **Decoding** (Definition 2.15): $D_q$ maps $\sum_{(a,b)\in\mathcal S}\alpha_{a,b}X(a)Z(b)E_q|\theta_{a,b}\rangle$ to $\sum\alpha_{a,b}|\theta_{a,b}\rangle|H_Za\rangle|H_Xb\rangle$.
--   9. **Observables** (Notation 3.4): $W_f=\sum_x(-1)^{f(x)}S_W|x\rangle\langle x|S_W$ with $S_X=H^{\otimes B}$, $S_Z=I$, and $W'_{f,W}=D_q^{\dagger}(W_f)_LD_q$.
--
--   **Formalization Note** $D_q$ is written entrywise as $\langle x,\sigma_Z,\sigma_X|D_q|y\rangle=\sum_{(a,b)\in\mathcal S,\,H_Za=\sigma_Z,\,H_Xb=\sigma_X}\overline{\langle y|X(a)Z(b)E_q|x\rangle}$. Its target register has $B+c_Z+c_X$ qubits, so $D_q$ is an isometry (a unitary only when the check rows are independent, contrary to Remark 2.16); $W'_{f,W}$ is well defined either way. Distances are valued in $\mathbb N\cup\{\infty\}$.
-- source:
--   Baocheng Sun, Thomas Vidick, Probabilistically Checking Quantum Proofs, with Interaction, arXiv:2606.09588v1, pp. 11-14, PDF 14-17, Definitions 2.5-2.8, 2.10, 2.13, 2.15, Lemma 2.9 (logical bases), Lemma 2.12 (the set S); p. 19, PDF 22, Notation 3.4 (W_f, W'_{f,W})

import Definitions.hex_2b.hex_56.Def_QIPCPQMA_LTC

/-!
# Pauli strings, CSS codes, the error decomposition and the encoding/decoding maps

Baocheng Sun, Thomas Vidick, *Probabilistically Checking Quantum Proofs, with Interaction*,
arXiv:2606.09588v1, Definitions 2.5–2.8, 2.10, 2.13, 2.15, the set `𝒮` of Lemma 2.12, the
logical bases of Lemma 2.9 and the operators `W_f`, `W'_{f,W}` of Notation 3.4
(pp. 11–14 and 19, PDF 14–17 and 22).

A state of `M` qubits is a vector `ψ : 𝔽₂^M → ℂ` in the computational basis (`ψ y = ⟨y|ψ⟩`),
an operator is a matrix indexed by `𝔽₂^M`. All objects are written out entrywise.
-/

namespace QIPCPQMA

open Matrix

/-- The two single-qubit Pauli observables used as bases, `W ∈ {X, Z}`. -/
inductive PauliBasis
  | X
  | Z
  deriving DecidableEq

/-- A vector of `M` qubits in the computational basis. -/
abbrev QVec (M : ℕ) := F2Vec M → ℂ

/-- The sign `(-1)^b` of a bit `b ∈ 𝔽₂`. -/
def sgn (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- Definitions 2.5–2.6: `X(e) = X^{e₁} ⊗ ⋯ ⊗ X^{e_M}`, i.e. `|y⟩ ↦ |y + e⟩`. -/
def pauliX {M : ℕ} (e : F2Vec M) : Matrix (F2Vec M) (F2Vec M) ℂ :=
  Matrix.of fun y' y => if y' = y + e then 1 else 0

/-- Definitions 2.5–2.6: `Z(e) = Z^{e₁} ⊗ ⋯ ⊗ Z^{e_M}`, i.e. `|y⟩ ↦ (-1)^{e·y} |y⟩`. -/
def pauliZ {M : ℕ} (e : F2Vec M) : Matrix (F2Vec M) (F2Vec M) ℂ :=
  Matrix.diagonal fun y => sgn (e ⬝ᵥ y)

/-- The condition `Im(H_Xᵀ) ⊥ Im(H_Zᵀ)` of Definition 2.7, i.e. `H_X H_Zᵀ = 0`. -/
def IsCSS {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) : Prop :=
  HX * HZᵀ = 0

/-- Definition 2.7: `ψ ∈ CSS(H_X, H_Z)`: `X(x)ψ = ψ` for every row `x` of `H_X` and
`Z(z)ψ = ψ` for every row `z` of `H_Z`. -/
def InCode {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (ψ : QVec M) : Prop :=
  (∀ j, pauliX (HX j) *ᵥ ψ = ψ) ∧ ∀ j, pauliZ (HZ j) *ᵥ ψ = ψ

/-- Definition 2.7: the number of logical qubits `k = log₂ |ker H_X / Im H_Zᵀ|
= dim ker H_X − dim Im H_Zᵀ` (no truncation occurs when `H_X H_Zᵀ = 0`). -/
noncomputable def logicalDim {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' HX)) -
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' HZᵀ))

/-- Definition 2.8: `d_{q,W} = min{|w| : w ∈ ker H_W ∖ Im H_{W'}ᵀ}` for the check matrix `H_W`
and the complementary check matrix `H_{W'}`; `d_{q,X}` is `dqW H_X H_Z` and `d_{q,Z}` is
`dqW H_Z H_X`. The minimum of the empty set (a code without logical qubits) is `⊤ = ∞`. -/
noncomputable def dqW {c c' M : ℕ} (HW : Matrix (Fin c) (Fin M) (ZMod 2))
    (HW' : Matrix (Fin c') (Fin M) (ZMod 2)) : ℕ∞ :=
  ⨅ w ∈ {w : F2Vec M | HW *ᵥ w = 0 ∧ w ∉ Set.range (fun y => HW'ᵀ *ᵥ y)}, (hw w : ℕ∞)

/-- Definition 2.7: the distance `d = min(d_{q,X}, d_{q,Z})` (minimum over the union). -/
noncomputable def dqCSS {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) : ℕ∞ :=
  min (dqW HX HZ) (dqW HZ HX)

/-- `wt(X(a)Z(b)) = |a ∨ b|`: the number of qubits on which `X(a)Z(b)` acts nontrivially. -/
def pauliWt {M : ℕ} (a b : F2Vec M) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ 0 ∨ b i ≠ 0).card

/-- Definition 2.13: `wt_cent(X(a)Z(b)) = min{wt(X(a')Z(b')X(a)Z(b)) : H_X b' = 0, H_Z a' = 0}`.
Up to a phase `X(a')Z(b')X(a)Z(b) = X(a + a')Z(b + b')`. -/
noncomputable def wtCent {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (a b : F2Vec M) : ℕ :=
  sInf {k | ∃ a' b' : F2Vec M, HX *ᵥ b' = 0 ∧ HZ *ᵥ a' = 0 ∧ pauliWt (a + a') (b + b') = k}

/-- The position of a bit string in the lexicographic order (first coordinate most significant,
`0 < 1`): `rank(a) = ∑_i a_i 2^{M-1-i}`. -/
def lexRankVec {M : ℕ} (a : F2Vec M) : ℕ :=
  ∑ i : Fin M, (a i).val * 2 ^ (M - 1 - i.val)

/-- Lexicographic rank of a pair `(a, b)` (compare `a` first, then `b`). -/
def lexRank {M : ℕ} (a b : F2Vec M) : ℕ := lexRankVec a * 2 ^ M + lexRankVec b

/-- The set `𝒮` of Lemma 2.12: one canonical representative `(a, b)` per syndrome pair
`(H_X b, H_Z a)`, namely the pair of minimum weight `|a ∨ b|` that is lexicographically smallest
among all pairs `(a', b')` with the same syndromes `H_X b' = H_X b`, `H_Z a' = H_Z a`. -/
noncomputable def repSet {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) : Finset (F2Vec M × F2Vec M) := by
  classical
  exact Finset.univ.filter fun ab : F2Vec M × F2Vec M =>
    ∀ a' b' : F2Vec M, HZ *ᵥ a' = HZ *ᵥ ab.1 → HX *ᵥ b' = HX *ᵥ ab.2 →
      pauliWt ab.1 ab.2 < pauliWt a' b' ∨
        (pauliWt ab.1 ab.2 = pauliWt a' b' ∧ lexRank ab.1 ab.2 ≤ lexRank a' b')

/-- Lemma 2.9's logical bases. `F, G ∈ 𝔽₂^{B×M}` are a pair of logical bases of `CSS(H_X, H_Z)`:
1. the rows of `F` (resp. `G`) are linearly independent;
2. each `X(F_i)` and each `Z(G_j)` is a logical operator: it commutes with every stabilizer
   generator `X(x)`, `Z(z)` (`x` a row of `H_X`, `z` a row of `H_Z`);
3. `X(F_i) Z(G_j) = (-1)^{1(i=j)} Z(G_j) X(F_i)`;
4. eq. (1): `F H_Zᵀ = G H_Xᵀ = 0`. -/
def IsLogicalBasis {cX cZ M B : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (F G : Matrix (Fin B) (Fin M) (ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) (fun i => F i) ∧
  LinearIndependent (ZMod 2) (fun i => G i) ∧
  (∀ i k, pauliX (F i) * pauliZ (HZ k) = pauliZ (HZ k) * pauliX (F i)) ∧
  (∀ i k, pauliX (F i) * pauliX (HX k) = pauliX (HX k) * pauliX (F i)) ∧
  (∀ j k, pauliZ (G j) * pauliX (HX k) = pauliX (HX k) * pauliZ (G j)) ∧
  (∀ j k, pauliZ (G j) * pauliZ (HZ k) = pauliZ (HZ k) * pauliZ (G j)) ∧
  (∀ i j, pauliX (F i) * pauliZ (G j) =
    (if i = j then (-1 : ℂ) else 1) • (pauliZ (G j) * pauliX (F i))) ∧
  F * HZᵀ = 0 ∧ G * HXᵀ = 0

/-- `H^{⊗M}`: `⟨y|H^{⊗M}|x⟩ = (-1)^{x·y} / √(2^M)`. -/
noncomputable def hadamardN (M : ℕ) : Matrix (F2Vec M) (F2Vec M) ℂ :=
  Matrix.of fun y x => sgn (y ⬝ᵥ x) / ((Real.sqrt (2 ^ M) : ℝ) : ℂ)

/-- `|+⟩^{⊗M}`. -/
noncomputable def plusState (M : ℕ) : QVec M := fun _ => ((Real.sqrt (2 ^ M) : ℝ) : ℂ)⁻¹

/-- `(I + P)/2` for an operator `P`. -/
noncomputable def halfPlus {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) :
    Matrix ι ι ℂ := (1 / 2 : ℂ) • (1 + P)

/-- Definition 2.10: the unnormalized logical basis vector
`|φ_a⟩ = ∏_j (I + (-1)^{a_j} Z(G_j))/2 · ∏_j (I + X((H_X)_j))/2 · ∏_j (I + Z((H_Z)_j))/2 |+⟩^{⊗M}`. -/
noncomputable def phiVec {cX cZ M B : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (G : Matrix (Fin B) (Fin M) (ZMod 2))
    (a : F2Vec B) : QVec M :=
  (((List.finRange B).map fun j => halfPlus (sgn (a j) • pauliZ (G j))).prod *
    ((List.finRange cX).map fun j => halfPlus (pauliX (HX j))).prod *
    ((List.finRange cZ).map fun j => halfPlus (pauliZ (HZ j))).prod) *ᵥ plusState M

/-- Definition 2.10: `E_q(|a⟩|0⟩) = |φ_a⟩ / ‖|φ_a⟩‖`, the codeword encoding the logical basis
state `|a⟩`. -/
noncomputable def codeBasis {cX cZ M B : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (G : Matrix (Fin B) (Fin M) (ZMod 2))
    (a : F2Vec B) : QVec M :=
  ((Real.sqrt (nsq (phiVec HX HZ G a)) : ℝ) : ℂ)⁻¹ • phiVec HX HZ G a

/-- Definition 2.15: the decoding map `D_q`, from `M` qubits to the logical register `L`
(`B` qubits) and the syndrome register `S = (H_Z a, H_X b)` (`c_Z + c_X` qubits). For
`ψ = ∑_{(a,b)∈𝒮} α_{a,b} X(a)Z(b) E_q(|θ_{a,b}⟩)` it returns
`∑_{(a,b)∈𝒮} α_{a,b} |θ_{a,b}⟩ |H_Z a⟩ |H_X b⟩`. Entrywise:
`⟨x, σ_Z, σ_X| D_q |y⟩ = ∑_{(a,b)∈𝒮, H_Z a = σ_Z, H_X b = σ_X} conj(⟨y| X(a)Z(b) E_q|x⟩)`
(at most one term is nonzero). -/
noncomputable def decodingMap {cX cZ M B : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (G : Matrix (Fin B) (Fin M) (ZMod 2)) :
    Matrix (F2Vec B × F2Vec cZ × F2Vec cX) (F2Vec M) ℂ :=
  Matrix.of fun xs y =>
    ∑ ab ∈ (repSet HX HZ).filter (fun ab => HZ *ᵥ ab.1 = xs.2.1 ∧ HX *ᵥ ab.2 = xs.2.2),
      star (((pauliX ab.1 * pauliZ ab.2) *ᵥ codeBasis HX HZ G xs.1) y)

/-- The phase operator `Z_f = ∑_x (-1)^{f(x)} |x⟩⟨x|` of a Boolean function `f`. -/
noncomputable def phaseOp {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ZMod 2) :
    Matrix ι ι ℂ :=
  Matrix.diagonal fun x => sgn (f x)

/-- `S_W = H^{⊗M}` for `W = X` and `S_W = I` for `W = Z` (Notation 3.1). -/
noncomputable def basisChange (M : ℕ) : PauliBasis → Matrix (F2Vec M) (F2Vec M) ℂ
  | .X => hadamardN M
  | .Z => 1

/-- Notation 3.4: `W_f = ∑_x (-1)^{f(x)} S_W |x⟩⟨x| S_W` on `B` qubits. -/
noncomputable def obsW (B : ℕ) (W : PauliBasis) (f : F2Vec B → ZMod 2) :
    Matrix (F2Vec B) (F2Vec B) ℂ :=
  basisChange B W * phaseOp f * basisChange B W

/-- Notation 3.4: `W'_{f,W} = D_q^† (W_f)_L D_q`, where `(W_f)_L` acts as `W_f` on the logical
register `L` and as the identity on the syndrome register. -/
noncomputable def obsWPrime {cX cZ M B : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (G : Matrix (Fin B) (Fin M) (ZMod 2))
    (W : PauliBasis) (f : F2Vec B → ZMod 2) : Matrix (F2Vec M) (F2Vec M) ℂ :=
  (decodingMap HX HZ G)ᴴ *
    (Matrix.of fun (xs xs' : F2Vec B × F2Vec cZ × F2Vec cX) =>
      obsW B W f xs.1 xs'.1 * if xs.2 = xs'.2 then 1 else 0) *
    decodingMap HX HZ G

end QIPCPQMA


