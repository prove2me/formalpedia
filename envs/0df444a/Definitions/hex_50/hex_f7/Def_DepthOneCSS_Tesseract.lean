-- Prove2me | Definitions.hex_50.hex_f7.Def_DepthOneCSS_Tesseract
-- name    : DepthOneCSS_Tesseract
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:09:58.965491+00:00
-- url     : https://prove2.me/theorems/50f717fa-5b74-5d16-a609-5ac50802282f
-- title:
--   The tesseract code, planes, squares, the logical basis of Eq. (2), its four layers of Fig. 2, the cube and its dual
-- statement:
--   Tesseract: qubits $x\in\mathbb F_2^4$, $S_X=S_Z$ spanned by $\{x_i=1\}$ ($i=1..4$) and the even-weight vertices (Eq. (1)). Planes $\{x,x+u,x+v,x+u+v\}$ ($u\ne v$ nonzero), squares (two coordinates fixed); logical qubits labelled by 2-subsets $I$ with $\bar X_I=X(\{x:x_i=0,i\in I\})$, $\bar Z_I=Z(\{x:x_j=0,j\notin I\})$. Non-Clifford layer: $T(L)$ or $T(L)^\dagger$ on each joining pair $L=\{x,x+e_4\}$ according as $x_1+x_2+x_3$ is even or odd; $\overline{\mathrm{CCZ}}_{14,24,34}$ = phase $(-1)^{\lambda_{14}\lambda_{24}\lambda_{34}}$. Partitions of the four layers of Fig. 2: joining pairs; joining pairs with $x_1=1$ (SWAP layer); S–CZ pairs $\{0001,0010\},\{0100,1000\},\{0101,1010\},\{0110,1001\},\{0111,1011\},\{1101,1110\}$; $\sqrt X$–CZ$_X$ pairs $\{0010,1011\},\{0011,1010\},\{0100,0101\},\{0110,1110\},\{0111,1111\},\{1100,1101\}$ (vertex $x_1x_2x_3x_4$, transcribed from the figure). The cube seed ($S_X=\langle\mathbf 1\rangle$, $S_Z=RM(1,3)$ on $\mathbb F_2^3$), its X/Z exchange, the identification of seed vertex $v$ with $(v,0)$ and its partner with $(v,1)$, and the twist $\mathrm{CNOT}(a\to a')\mathrm{CNOT}(a\to b')$.
--
--   **Formalization Note** Encoding notes: qubits are finite types; a set of qubits is its indicator vector in 𝔽₂^qubits; distances are ℕ∞-valued with ∞ for an empty minimum.
-- source:
--   Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Sec. II pp. 2-3 (Eqs. (1)-(2), Fig. 2); Sec. IV E p. 9

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

/-!
The tesseract code, the cube and their layers (Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1,
Sec. II, pp. 2-3, Eqs. (1)-(2), Fig. 2; Sec. IV E, p. 9, Fig. 3(c)).

Qubits of the tesseract are the 16 vertices `x = x₁x₂x₃x₄ ∈ 𝔽₂⁴` (`Fin 4 → ZMod 2`, coordinate
`xᵢ` is `x (i - 1)`). The cube `[[8,3,2]]` lives on the vertices `𝔽₂³` of the 3-cube.
-/

namespace DepthOneCSS

open Finset Matrix Complex

/-- Vertices of the tesseract, `𝔽₂⁴`. -/
abbrev TVert := Fin 4 → ZMod 2

/-- Vertices of the 3-cube, `𝔽₂³`. -/
abbrev CVert := Fin 3 → ZMod 2

/-- The tesseract code of Eq. (1): `X(c)` and `Z(c)` for `c` the eight vertices with `xᵢ = 1`
(`i = 1, …, 4`) and the eight even-weight vertices. -/
def tesseract : CSSCode TVert :=
  let checks : List (BVec TVert) :=
    (List.finRange 4).map (fun i => ind (univ.filter fun x : TVert => x i = 1)) ++
      [ind (univ.filter fun x : TVert => ∑ i, x i = 0)]
  CSSCode.ofChecks checks checks

/-- `e₄ = 0001`. -/
def e4 : TVert := Pi.single 3 1

/-- A plane `{x, x+u, x+v, x+u+v}` with `u, v` distinct and nonzero (p. 2). -/
def IsPlane (P : Finset TVert) : Prop :=
  ∃ x u v : TVert, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ P = {x, x + u, x + v, x + u + v}

/-- A square: a plane on which two coordinates are fixed (p. 3). -/
def IsSquare (P : Finset TVert) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ ∃ a b : ZMod 2, P = univ.filter fun x => x i = a ∧ x j = b

/-- The six logical qubits, labelled by the two-element subsets `I ⊂ {1,2,3,4}` (as subsets
of `Fin 4`). -/
abbrev TPair := {I : Finset (Fin 4) // I.card = 2}

/-- `X̄_I = X({x : xᵢ = 0 for i ∈ I})` of Eq. (2). -/
def tessXbar (I : TPair) : BVec TVert := ind (univ.filter fun x : TVert => ∀ i ∈ I.1, x i = 0)

/-- `Z̄_I = Z({x : xⱼ = 0 for j ∉ I})` of Eq. (2). -/
def tessZbar (I : TPair) : BVec TVert := ind (univ.filter fun x : TVert => ∀ j, j ∉ I.1 → x j = 0)

/-- The logical qubit `{a, b}` (paper labels `a, b ∈ {1,2,3,4}`). -/
def tpair (a b : Fin 4) (h : ({a, b} : Finset (Fin 4)).card = 2) : TPair := ⟨{a, b}, h⟩

/-- `T(L)†`. -/
noncomputable def tParityDag {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Finset ι) : Op ι :=
  (tParity L)ᴴ

/-- The joining pair `{x, x + e₄}`. -/
def joiningPair (x : TVert) : Finset TVert := {x, x + e4}

/-- The non-Clifford layer of the tesseract (p. 3): `T(L)` or `T(L)†` on each joining pair
`L = {x, x + e₄}` (`x₄ = 0`) according as `x₁ + x₂ + x₃` is even or odd. -/
noncomputable def tessTLayer : Op TVert :=
  (((univ.filter fun x : TVert => x 3 = 0).toList).map fun x =>
    if x 0 + x 1 + x 2 = 0 then tParity (joiningPair x) else tParityDag (joiningPair x)).prod

/-- `CCZ_{14,24,34}` on the six logical qubits: phase `(-1)^{λ₁₄ λ₂₄ λ₃₄}`. -/
def tessCCZ : Matrix (BVec TPair) (BVec TPair) ℂ :=
  Matrix.diagonal fun lam =>
    (-1 : ℂ) ^ (lam (tpair 0 3 (by decide)) * lam (tpair 1 3 (by decide)) *
      lam (tpair 2 3 (by decide))).val

/-- The vertex `x₁x₂x₃x₄` from its bits. -/
def tv (a b c d : ZMod 2) : TVert := ![a, b, c, d]

/-- The partition of a pair layer given by its list of pairs (other qubits singletons): each
qubit is labelled by the first member of its pair, or by itself. -/
def pairPartition {ι : Type*} [DecidableEq ι] (pairs : List (ι × ι)) (x : ι) : ι :=
  match pairs.find? (fun p => p.1 = x ∨ p.2 = x) with
  | some p => p.1
  | none => x

/-- Partition of the non-Clifford layer: the eight joining pairs. -/
def tessTPartition (x : TVert) : TVert := Function.update x 3 0

/-- Partition of the SWAP layer of Fig. 2 (p. 3, upper right panel): the joining pairs
`{x, x + e₄}` with `x₁ = 1` (columns `101, 100, 111, 110`), the other qubits idle. -/
def tessSwapPartition (x : TVert) : TVert := if x 0 = 1 then Function.update x 3 0 else x

/-- Pairs of the S–CZ layer of Fig. 2 (p. 3, lower left panel), transcribed from the figure:
`{0001, 0010}`, `{0100, 1000}`, `{0101, 1010}`, `{0110, 1001}`, `{0111, 1011}`,
`{1101, 1110}` (vertex `x₁x₂x₃x₄`); `0000, 0011, 1111, 1100` receive single-qubit gates. -/
def tessSCZPairs : List (TVert × TVert) :=
  [(tv 0 0 0 1, tv 0 0 1 0), (tv 0 1 0 0, tv 1 0 0 0), (tv 0 1 0 1, tv 1 0 1 0),
    (tv 0 1 1 0, tv 1 0 0 1), (tv 0 1 1 1, tv 1 0 1 1), (tv 1 1 0 1, tv 1 1 1 0)]

/-- Pairs of the `√X`–CZ_X layer of Fig. 2 (p. 3, lower right panel), transcribed from the
figure: `{0010, 1011}`, `{0011, 1010}`, `{0100, 0101}`, `{0110, 1110}`, `{0111, 1111}`,
`{1100, 1101}`; `0000, 0001, 1000, 1001` receive single-qubit gates. -/
def tessSXPairs : List (TVert × TVert) :=
  [(tv 0 0 1 0, tv 1 0 1 1), (tv 0 0 1 1, tv 1 0 1 0), (tv 0 1 0 0, tv 0 1 0 1),
    (tv 0 1 1 0, tv 1 1 1 0), (tv 0 1 1 1, tv 1 1 1 1), (tv 1 1 0 0, tv 1 1 0 1)]

/-- The cube seed `[[8,3,2]]` (Sec. IV E, p. 9): `S_X` spanned by the set of all eight
vertices, `S_Z = RM(1,3)` spanned by it and the faces `{vⱼ = 1}`. -/
def cubeSeed : CSSCode CVert :=
  CSSCode.ofChecks [fun _ => 1]
    ((fun _ => 1) :: (List.finRange 3).map fun j => ind (univ.filter fun v : CVert => v j = 1))

/-- The cube with X and Z exchanged (the kernel of the tesseract). -/
def dualCubeKernel : CSSCode CVert := ⟨cubeSeed.SZ, cubeSeed.SX⟩

/-- Identification of the coupled qubits with the tesseract: seed vertex `v` is `(v, 0)` and its
kernel partner is `(v, 1)`; a tesseract vertex `x` comes from `inl (x₁x₂x₃)` if `x₄ = 0` and
from `inr (x₁x₂x₃)` if `x₄ = 1`. -/
def tessFromCoupled (x : TVert) : CVert ⊕ CVert :=
  if x 3 = 0 then Sum.inl ![x 0, x 1, x 2] else Sum.inr ![x 0, x 1, x 2]

/-- Transport of a code on `CVert ⊕ CVert` to the tesseract vertices. -/
def toTesseract (C : CSSCode (CVert ⊕ CVert)) : CSSCode TVert :=
  ⟨C.SX.map (LinearMap.funLeft (ZMod 2) (ZMod 2) tessFromCoupled),
    C.SZ.map (LinearMap.funLeft (ZMod 2) (ZMod 2) tessFromCoupled)⟩

/-- The twist `CNOT(a → a') CNOT(a → b')` (Sec. IV E, p. 9, with `a = 1`, `b = 2`, kernel
partners `9`, `10`): seed vertex `a` controls CNOTs onto the kernel partners of `a` and `b`. -/
def twistAB (a b : CVert) : Matrix CVert CVert (ZMod 2) :=
  Matrix.of fun q i => if i = a ∧ (q = a ∨ q = b) then 1 else 0

end DepthOneCSS


