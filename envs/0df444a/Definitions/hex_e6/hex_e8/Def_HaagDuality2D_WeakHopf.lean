-- Prove2me | Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
-- name    : HaagDuality2D_WeakHopf
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:25.576117+00:00
-- url     : https://prove2.me/theorems/e6e8249f-7879-545e-8d1d-320b7715c1ff
-- title:
--   C*-weak Hopf algebras, their duals, Haar integral, $J$, $\imath$, $\hat\jmath$, $\Omega$, $\omega$, $\xi_L,\xi_R,\xi$, biconnectedness
-- statement:
--   A **C\*-weak Hopf algebra** (Definitions 3.1.1–3.1.3) is a finite-dimensional unital C\*-algebra $A$ with a comultiplication $\Delta:A\to A\otimes A$ and counit $\varepsilon:A\to\mathbb C$ forming a coassociative, counital coalgebra, such that $\Delta$ is multiplicative and $*$-preserving, the unit is weakly comultiplicative,
--   $$1_{(1)}\otimes1_{(2)}\otimes1_{(3)}=1_{(1)}\otimes1_{(2)}1_{(1')}\otimes1_{(2')}=1_{(1)}\otimes1_{(1')}1_{(2)}\otimes1_{(2')},$$
--   the counit is weakly multiplicative, $\varepsilon(xyz)=\varepsilon(xy_{(1)})\varepsilon(y_{(2)}z)=\varepsilon(xy_{(2)})\varepsilon(y_{(1)}z)$, and an antimultiplicative, anticomultiplicative antipode $S$ satisfies $x_{(1)}S(x_{(2)})=\varepsilon(1_{(1)}x)1_{(2)}$ and $S(x_{(1)})x_{(2)}=1_{(1)}\varepsilon(x1_{(2)})$ (Sweedler notation).
--
--   The dual $A^*$ is again a C\*-weak Hopf algebra (Remark 3.1.4). It is carried here as a second C\*-algebra $B$ with a non-degenerate pairing $\langle\cdot,\cdot\rangle:B\times A\to\mathbb C$ such that $\langle\phi\psi,x\rangle=\langle\phi,x_{(1)}\rangle\langle\psi,x_{(2)}\rangle$, $1_B=\varepsilon$, $\langle\phi_{(1)}\otimes\phi_{(2)},x\otimes y\rangle=\langle\phi,xy\rangle$, $\varepsilon_B(\phi)=\langle\phi,1\rangle$, $\langle\hat S(\phi),x\rangle=\langle\phi,S(x)\rangle$ and $\langle\phi^*,x\rangle=\overline{\langle\phi,S(x^*)\rangle}$ (as printed in Remark 3.1.4). The "dual analogue" of any construction below is the same construction applied to the swapped pair $(B,A)$.
--
--   Built from these: the counital maps $\varepsilon_L(x)=x_{(1)}S(x_{(2)})$, $\varepsilon_R(x)=S(x_{(1)})x_{(2)}$ and their images $A^L$, $A^R$ (Eqs. (43)–(44)); the hypercenter $\mathrm{Hyp}\,A=A^L\cap A^R\cap\mathrm{Center}\,A$; left and right integrals; the Haar integral $h$ (the two-sided integral with $\varepsilon_L(h)=\varepsilon_R(h)=1$, Theorem B.1.3) and its dual analogue $\hat h\in A^*$; the Haar conditional expectations $E_L(x)=\langle\hat h,x_{(2)}\rangle x_{(1)}$, $E_R(x)=\langle\hat h,x_{(1)}\rangle x_{(2)}$; $g_L=E_L(h)^{1/2}$, $g_R=E_R(h)^{1/2}$ and the canonical grouplike element $g=g_Lg_R^{-1}$ (Proposition B.1.8); the map $J(x)=g^{-1/2}S(x)g^{1/2}$ (Eq. (161)); the index element $\imath=\varepsilon_L(hg_L^{-2})$ (Lemma B.2.3); $\hat\jmath=\langle\varepsilon_{(2)},\imath\rangle\varepsilon_{(1)}\in A^*$ (Lemma B.2.5) and its dual analogue $\jmath\in A$; and the explicit elements of Appendix B.3: $\Omega=\imath^{-1}g_L^{-1}hg_L^{-1}$, its dual analogue $\omega\in A^*$, $J^L(x)=g_L^{-1}S(x)g_L$, $J^R(x)=g_LS^{-1}(x)g_L^{-1}$, $\xi_L=\imath^{1/2}\jmath^{1/2}g_L$, $\xi_R=\imath^{1/2}\jmath^{1/2}g_R$, $\xi=\xi_L\xi_R$, the element $\xi_L\xi_R^{-1}$ (written $g$ in Section 3.4), and $\hat\xi_L,\hat\xi_R$.
--
--   The trivial $*$-representation of $A$ acts on $H_\varepsilon=(A^*)_R$ by $\Phi_\varepsilon(x)f=\langle f_{(2)},x\rangle f_{(1)}$ (Eq. (46)); $A$ is **biconnected** (Definition 3.1.7) if this representation and the corresponding one of $A^*$ admit no decomposition into two non-zero invariant subspaces.
--
--   These are the algebraic objects from which the paper's tensor network and its parent Hamiltonian are built.
--
--   **Formalization Note** Fractional powers and inverses are the continuous functional calculus (`CFC.sqrt`, real powers `x ^ (t : ℝ)`), meaningful for the positive invertible elements involved. The Haar integral is selected by `Classical.epsilon` from its characterization, which has at most one solution. The dual star is the one printed in Remark 3.1.4, $\langle\phi^*,x\rangle:=\overline{\langle\phi,S(x^*)\rangle}$. The pairing also records the mirrored identity $\langle\phi,x^*\rangle=\overline{\langle\hat S(\phi^*),x\rangle}$ (the same formula for the dual pair $(A^*,A^{**}\cong A)$; true for the canonical dual since $S(S(x)^*)=x^*$), which makes the notion symmetric under swapping $A$ and $B$.
-- source:
--   Y. Ogata, D. Pérez-García, A. Ruiz-de-Alarcón, Haag Duality for 2D Quantum Spin Systems, arXiv:2509.23734v2, p. 11-13, 61-67, Definitions 3.1.1–3.1.3, Remark 3.1.4, Eqs. (43)–(46), Definitions 3.1.6–3.1.7, Definition B.1.1, Theorem B.1.3, Proposition B.1.8, Eq. (161), Definition B.2.2, Lemmas B.2.3, B.2.5, Appendix B.3

import Mathlib

open scoped TensorProduct ComplexOrder

namespace HaagDuality2D

/-! # C*-weak Hopf algebras (arXiv:2509.23734v2, Section 3.1 and Appendix B)

Definitions 3.1.1–3.1.3, Remark 3.1.4, Eq. (43), Definitions 3.1.6–3.1.7, Definition B.1.1,
Theorem B.1.3 (Haar integral), Proposition B.1.8 (`g = g_L g_R⁻¹`), Eq. (161) (`J`),
Definition B.2.2, Lemma B.2.3 (`ı`), Lemma B.2.5 (`ȷ̂`), and the explicit elements of
Appendix B.3 (`Ω`, `J^L`, `J^R`, `ξ_L`, `ξ_R`, `ξ`).

The dual `A*` of a C*-weak Hopf algebra is again one (Remark 3.1.4). To have positivity and
functional calculus on the dual side ("dual analogues" `ω`, `ĥ`, `ȷ`, `ξ̂_R`, …) the dual is
carried as a second C*-algebra `B` together with a non-degenerate pairing `B × A → ℂ`
satisfying the formulas of Remark 3.1.4 (`CWHAPair`). Every construction below is defined for a
pair `(A, B)`; its dual analogue is the same construction applied to the swapped pair `(B, A)`.
-/

section Structure

variable (A : Type*) [CStarAlgebra A]

/-- Definitions 3.1.1 and 3.1.3: the coalgebra structure `(Δ, ε)` and antipode `S` of a
C*-weak Hopf algebra on the (finite-dimensional, unital) C*-algebra `A`, with the axioms
(1)–(5) of Definition 3.1.3. -/
structure CWHA where
  /-- comultiplication `Δ : A → A ⊗ A` -/
  comul : A →ₗ[ℂ] A ⊗[ℂ] A
  /-- counit `ε : A → ℂ` -/
  counit : A →ₗ[ℂ] ℂ
  /-- antipode `S : A → A` -/
  antipode : A →ₗ[ℂ] A
  /-- Def. 3.1.1 (1): `(Δ ⊗ Id) ∘ Δ = (Id ⊗ Δ) ∘ Δ` -/
  coassoc : (TensorProduct.assoc ℂ A A A).toLinearMap ∘ₗ comul.rTensor A ∘ₗ comul =
    comul.lTensor A ∘ₗ comul
  /-- Def. 3.1.1 (2): `(ε ⊗ Id) ∘ Δ = Id` -/
  counit_left : (TensorProduct.lid ℂ A).toLinearMap ∘ₗ counit.rTensor A ∘ₗ comul = LinearMap.id
  /-- Def. 3.1.1 (2): `(Id ⊗ ε) ∘ Δ = Id` -/
  counit_right : (TensorProduct.rid ℂ A).toLinearMap ∘ₗ counit.lTensor A ∘ₗ comul = LinearMap.id
  /-- Def. 3.1.3 (1): `Δ` is multiplicative -/
  comul_mul : ∀ x y : A, comul (x * y) = comul x * comul y
  /-- Def. 3.1.3 (2): the `∗`-operation is comultiplicative -/
  comul_star : ∀ x : A, comul (star x) = star (comul x)
  /-- Def. 3.1.3 (3), first equality: `1₍₁₎ ⊗ 1₍₂₎ ⊗ 1₍₃₎ = 1₍₁₎ ⊗ 1₍₂₎1₍₁'₎ ⊗ 1₍₂'₎` -/
  unit_weak_left : comul.rTensor A (comul 1) =
    (comul 1 ⊗ₜ[ℂ] (1 : A)) * (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] comul 1)
  /-- Def. 3.1.3 (3), second equality: `1₍₁₎ ⊗ 1₍₂₎ ⊗ 1₍₃₎ = 1₍₁₎ ⊗ 1₍₁'₎1₍₂₎ ⊗ 1₍₂'₎` -/
  unit_weak_right : comul.rTensor A (comul 1) =
    (TensorProduct.assoc ℂ A A A).symm ((1 : A) ⊗ₜ[ℂ] comul 1) * (comul 1 ⊗ₜ[ℂ] (1 : A))
  /-- Def. 3.1.3 (4), first equality: `ε(xyz) = ε(x y₍₁₎) ε(y₍₂₎ z)` -/
  counit_weak_left : ∀ x y z : A, counit (x * y * z) =
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (counit ∘ₗ LinearMap.mulLeft ℂ x)
      (counit ∘ₗ LinearMap.mulRight ℂ z)) (comul y)
  /-- Def. 3.1.3 (4), second equality: `ε(xyz) = ε(x y₍₂₎) ε(y₍₁₎ z)` -/
  counit_weak_right : ∀ x y z : A, counit (x * y * z) =
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (counit ∘ₗ LinearMap.mulRight ℂ z)
      (counit ∘ₗ LinearMap.mulLeft ℂ x)) (comul y)
  /-- Def. 3.1.3 (5): `x₍₁₎ S(x₍₂₎) = ⟨ε, 1₍₁₎ x⟩ 1₍₂₎` -/
  antipode_left : ∀ x : A, LinearMap.mul' ℂ A (antipode.lTensor A (comul x)) =
    (TensorProduct.lid ℂ A) ((counit ∘ₗ LinearMap.mulRight ℂ x).rTensor A (comul 1))
  /-- Def. 3.1.3 (5): `S(x₍₁₎) x₍₂₎ = 1₍₁₎ ⟨ε, x 1₍₂₎⟩` -/
  antipode_right : ∀ x : A, LinearMap.mul' ℂ A (antipode.rTensor A (comul x)) =
    (TensorProduct.rid ℂ A) ((counit ∘ₗ LinearMap.mulLeft ℂ x).lTensor A (comul 1))
  /-- Def. 3.1.3 (5): `S` is antimultiplicative -/
  antipode_antimul : ∀ x y : A, antipode (x * y) = antipode y * antipode x
  /-- Def. 3.1.3 (5): `S` is anticomultiplicative -/
  antipode_anticomul : ∀ x : A,
    comul (antipode x) = TensorProduct.map antipode antipode (TensorProduct.comm ℂ A A (comul x))

end Structure

section Pair

variable (A B : Type*) [CStarAlgebra A] [CStarAlgebra B]

/-- Remark 3.1.4: a C*-weak Hopf algebra `A` together with its dual C*-weak Hopf algebra,
realised as a C*-algebra `B` with a non-degenerate pairing `⟨·,·⟩ : B × A → ℂ` (so `B ≅ A*`)
such that `⟨ϕψ, x⟩ = ⟨ϕ, x₍₁₎⟩⟨ψ, x₍₂₎⟩`, `1_B = ε`, `⟨ϕ₍₁₎ ⊗ ϕ₍₂₎, x ⊗ y⟩ = ⟨ϕ, xy⟩`,
`ε_B(ϕ) = ⟨ϕ, 1⟩`, `⟨Ŝ(ϕ), x⟩ = ⟨ϕ, S(x)⟩`, and the dual ∗-operation
`⟨ϕ∗, x⟩ = conj ⟨ϕ, S(x∗)⟩`, exactly as printed in Remark 3.1.4. The field `pair_star'` is the
same star compatibility read from the side of `A` (`⟨ϕ, x∗⟩ = conj ⟨Ŝ(ϕ∗), x⟩`, which holds for
the canonical dual because `S(S(x)∗) = x∗` in a C*-weak Hopf algebra); it is the formula of
Remark 3.1.4 for the dual pair `(A*, A** ≅ A)` and makes the notion symmetric under `swap`. -/
structure CWHAPair where
  /-- the C*-weak Hopf structure of `A` -/
  hA : CWHA A
  /-- the C*-weak Hopf structure of the dual `B ≅ A*` -/
  hB : CWHA B
  /-- the pairing `⟨ϕ, x⟩` -/
  pair : B →ₗ[ℂ] A →ₗ[ℂ] ℂ
  /-- `B → A*` is bijective -/
  pair_bijective : Function.Bijective pair
  /-- `A → B*` is bijective -/
  pair_flip_bijective : Function.Bijective pair.flip
  pair_mul : ∀ (ϕ ψ : B) (x : A),
    pair (ϕ * ψ) x = (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (pair ϕ) (pair ψ)) (hA.comul x)
  pair_one : ∀ x : A, pair 1 x = hA.counit x
  pair_star : ∀ (ϕ : B) (x : A), pair (star ϕ) x = starRingEnd ℂ (pair ϕ (hA.antipode (star x)))
  pair_comul : ∀ (ϕ : B) (x y : A),
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (pair.flip x) (pair.flip y)) (hB.comul ϕ) = pair ϕ (x * y)
  pair_counit : ∀ ϕ : B, hB.counit ϕ = pair ϕ 1
  pair_antipode : ∀ (ϕ : B) (x : A), pair (hB.antipode ϕ) x = pair ϕ (hA.antipode x)
  pair_star' : ∀ (ϕ : B) (x : A), pair ϕ (star x) = starRingEnd ℂ (pair (hB.antipode (star ϕ)) x)

variable {A B}

/-- The dual pair `(B, A)`: `B` with its own dual `B* ≅ A` (canonical identification `A** ≅ A`).
A construction applied to `P.swap` is the paper's "dual analogue" of that construction. -/
noncomputable def CWHAPair.swap (P : CWHAPair A B) : CWHAPair B A where
  hA := P.hB
  hB := P.hA
  pair := P.pair.flip
  pair_bijective := P.pair_flip_bijective
  pair_flip_bijective := P.pair_bijective
  pair_mul := fun x y ϕ => (P.pair_comul ϕ x y).symm
  pair_one := fun ϕ => (P.pair_counit ϕ).symm
  pair_star := fun x ϕ => P.pair_star' ϕ x
  pair_comul := fun x ϕ ψ => (P.pair_mul ϕ ψ x).symm
  pair_counit := fun x => (P.pair_one x).symm
  pair_antipode := fun x ϕ => (P.pair_antipode ϕ x).symm
  pair_star' := fun x ϕ => P.pair_star ϕ x

end Pair

section Maps

variable {A : Type*} [CStarAlgebra A]

/-- `x ↦ ⟨f, x₍₁₎⟩ x₍₂₎`, i.e. `(f ⊗ Id)` followed by `ℂ ⊗ A ≅ A`. -/
noncomputable def slotL (f : A →ₗ[ℂ] ℂ) : A ⊗[ℂ] A →ₗ[ℂ] A :=
  (TensorProduct.lid ℂ A).toLinearMap ∘ₗ f.rTensor A

/-- `x ↦ x₍₁₎ ⟨f, x₍₂₎⟩`, i.e. `(Id ⊗ f)` followed by `A ⊗ ℂ ≅ A`. -/
noncomputable def slotR (f : A →ₗ[ℂ] ℂ) : A ⊗[ℂ] A →ₗ[ℂ] A :=
  (TensorProduct.rid ℂ A).toLinearMap ∘ₗ f.lTensor A

/-- Eq. (43): the source counital map `ε_L(x) = x₍₁₎ S(x₍₂₎)`. -/
noncomputable def CWHA.epsL (W : CWHA A) : A →ₗ[ℂ] A :=
  LinearMap.mul' ℂ A ∘ₗ W.antipode.lTensor A ∘ₗ W.comul

/-- Eq. (43): the target counital map `ε_R(x) = S(x₍₁₎) x₍₂₎`. -/
noncomputable def CWHA.epsR (W : CWHA A) : A →ₗ[ℂ] A :=
  LinearMap.mul' ℂ A ∘ₗ W.antipode.rTensor A ∘ₗ W.comul

/-- Eq. (44): `A^L = ε_L(A)`. -/
noncomputable def CWHA.AL (W : CWHA A) : Submodule ℂ A := LinearMap.range W.epsL

/-- Eq. (44): `A^R = ε_R(A)`. -/
noncomputable def CWHA.AR (W : CWHA A) : Submodule ℂ A := LinearMap.range W.epsR

/-- Definition B.2.2: the hypercenter `Hyp A = A^L ∩ A^R ∩ Center A`. -/
def CWHA.Hyp (W : CWHA A) : Set A :=
  (W.AL : Set A) ∩ (W.AR : Set A) ∩ Set.center A

/-- Definition 3.1.2 (1): `x` is cocentral, `x₍₁₎ ⊗ x₍₂₎ = x₍₂₎ ⊗ x₍₁₎`. -/
def CWHA.IsCocentral (W : CWHA A) (x : A) : Prop :=
  W.comul x = TensorProduct.comm ℂ A A (W.comul x)

/-- Definition 3.1.2 (2): `x` is non-degenerate: every `y` is `⟨ϕ, x₍₁₎⟩ x₍₂₎` and
`x₍₁₎ ⟨ψ, x₍₂₎⟩` for some functionals `ϕ, ψ`. -/
def CWHA.IsNondegenerate (W : CWHA A) (x : A) : Prop :=
  ∀ y : A, ∃ ϕ ψ : A →ₗ[ℂ] ℂ, slotL ϕ (W.comul x) = y ∧ slotR ψ (W.comul x) = y

/-- Definition 3.1.2 (4): `F` is anticomultiplicative. -/
def CWHA.IsAnticomultiplicative (W : CWHA A) (F : A →ₗ[ℂ] A) : Prop :=
  ∀ x : A, W.comul (F x) = TensorProduct.map F F (TensorProduct.comm ℂ A A (W.comul x))

/-- Definition B.1.1 (1): a left integral, `x ℓ = ε_L(x) ℓ`. -/
def CWHA.IsLeftIntegral (W : CWHA A) (l : A) : Prop := ∀ x : A, x * l = W.epsL x * l

/-- Definition B.1.1 (2): a right integral, `r x = r ε_R(x)`. -/
def CWHA.IsRightIntegral (W : CWHA A) (r : A) : Prop := ∀ x : A, r * x = r * W.epsR x

/-- Theorem B.1.3: the Haar integral is the two-sided integral with `ε_L(h) = ε_R(h) = 1`
(such an element is unique: if `h, h'` are two of them then `h'h = ε_L(h')h = h` and
`h'h = h'ε_R(h) = h'`). -/
def CWHA.IsHaarIntegral (W : CWHA A) (h : A) : Prop :=
  W.IsLeftIntegral h ∧ W.IsRightIntegral h ∧ W.epsL h = 1 ∧ W.epsR h = 1

/-- Theorem B.1.3: the Haar integral `h` of `A` (it exists by [Böhm–Szlachányi, Thm 4.5]). -/
noncomputable def CWHA.haar (W : CWHA A) : A := Classical.epsilon W.IsHaarIntegral

end Maps

section Constructions

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

namespace CWHAPair

variable (P : CWHAPair A B)

/-- The Haar integral `h ∈ A` (Theorem B.1.3). -/
noncomputable def haar : A := P.hA.haar

/-- The Haar integral `ĥ ∈ B ≅ A*` of the dual (Theorem B.1.3). -/
noncomputable def hhat : B := P.hB.haar

/-- Eq. (159): the left Haar conditional expectation `E_L(x) = ⟨ĥ, x₍₂₎⟩ x₍₁₎`. -/
noncomputable def EL : A →ₗ[ℂ] A := slotR (P.pair P.hhat) ∘ₗ P.hA.comul

/-- Eq. (160): the right Haar conditional expectation `E_R(x) = ⟨ĥ, x₍₁₎⟩ x₍₂₎`. -/
noncomputable def ER : A →ₗ[ℂ] A := slotL (P.pair P.hhat) ∘ₗ P.hA.comul

/-- Proposition B.1.8: `g_L = E_L(h)^{1/2}`. -/
noncomputable def gL : A := CFC.sqrt (P.EL P.haar)

/-- Proposition B.1.8: `g_R = E_R(h)^{1/2}`. -/
noncomputable def gR : A := CFC.sqrt (P.ER P.haar)

/-- The canonical grouplike element `g = g_L g_R⁻¹` (Theorem B.1.7, factorised as in
Proposition B.1.8). -/
noncomputable def g : A := P.gL * P.gR ^ (-1 : ℝ)

/-- Eq. (161): `J(x) = g^{-1/2} S(x) g^{1/2}` (the map of Proposition 3.1.8). -/
noncomputable def J : A →ₗ[ℂ] A :=
  LinearMap.mulLeft ℂ (P.g ^ (-(1 / 2) : ℝ)) ∘ₗ LinearMap.mulRight ℂ (P.g ^ ((1 / 2) : ℝ)) ∘ₗ
    P.hA.antipode

/-- Lemma B.2.3: the index element `ı = ε_L(h g_L^{-2})`. -/
noncomputable def iota : A := P.hA.epsL (P.haar * P.gL ^ (-2 : ℝ))

/-- Lemma B.2.5: `ȷ̂ = ⟨ε₍₂₎, ı⟩ ε₍₁₎ ∈ A*`, where `ε₍₁₎ ⊗ ε₍₂₎` is the coproduct of the unit
`ε = 1_B` of the dual. -/
noncomputable def jhat : B := slotR (P.pair.flip P.iota) (P.hB.comul 1)

/-- The dual analogue `ı̂ ∈ A*` of `ı` (Appendix B.2). -/
noncomputable def iotaHat : B := P.swap.iota

/-- The dual analogue `ȷ ∈ A` of `ȷ̂` (Appendix B.2, Lemma B.2.6). -/
noncomputable def jA : A := P.swap.jhat

/-- Appendix B.3 (1): the pulling-through element `Ω = ı⁻¹ g_L⁻¹ h g_L⁻¹`. -/
noncomputable def Omega : A :=
  P.iota ^ (-1 : ℝ) * P.gL ^ (-1 : ℝ) * P.haar * P.gL ^ (-1 : ℝ)

/-- `ω ∈ A*`, the dual analogue of `Ω` (Theorem 3.3.1 (1)). -/
noncomputable def omega : B := P.swap.Omega

/-- Appendix B.3 (3): `J^L(x) = g_L⁻¹ S(x) g_L`. -/
noncomputable def JL (x : A) : A := P.gL ^ (-1 : ℝ) * P.hA.antipode x * P.gL

/-- Appendix B.3 (3): `J^R(x) = g_L S⁻¹(x) g_L⁻¹`. -/
noncomputable def JR (x : A) : A :=
  P.gL * Function.invFun P.hA.antipode x * P.gL ^ (-1 : ℝ)

/-- Appendix B.3 (5): `ξ_L = ı^{1/2} ȷ^{1/2} g_L`. -/
noncomputable def xiL : A := P.iota ^ ((1 / 2) : ℝ) * P.jA ^ ((1 / 2) : ℝ) * P.gL

/-- Appendix B.3 (5): `ξ_R = ı^{1/2} ȷ^{1/2} g_R`. -/
noncomputable def xiR : A := P.iota ^ ((1 / 2) : ℝ) * P.jA ^ ((1 / 2) : ℝ) * P.gR

/-- Appendix B.3 (5): `ξ = ξ_L ξ_R`. -/
noncomputable def xi : A := P.xiL * P.xiR

/-- Theorem 3.3.1 (7) and Section 3.4: `g := ξ_L ξ_R⁻¹` as written in the tensor network. -/
noncomputable def gxi : A := P.xiL * P.xiR ^ (-1 : ℝ)

/-- The dual analogue `ξ̂_L ∈ A*` of `ξ_L` (Theorem 3.3.1 (6)). -/
noncomputable def xiLhat : B := P.swap.xiL

/-- The dual analogue `ξ̂_R ∈ A*` of `ξ_R` (Theorem 3.3.1 (6)). -/
noncomputable def xiRhat : B := P.swap.xiR

end CWHAPair

end Constructions

section Biconnected

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Eq. (46): the trivial ∗-representation of `A` on `H_ε = (A*)_R` (here `B_R`),
`Φ_ε(x) f = ⟨f₍₂₎, x⟩ f₍₁₎`. -/
noncomputable def CWHAPair.trivRep (P : CWHAPair A B) (x : A) : B →ₗ[ℂ] B :=
  slotR (P.pair.flip x) ∘ₗ P.hB.comul

/-- A representation `ρ` of `A` on the subspace `H` is indecomposable: `H` admits no
decomposition `H = W₁ ⊕ W₂` into two non-zero `ρ`-invariant subspaces. -/
def IsIndecomposableOn {A V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : A → V →ₗ[ℂ] V) (H : Submodule ℂ V) : Prop :=
  ∀ W₁ W₂ : Submodule ℂ V, W₁ ≤ H → W₂ ≤ H →
    (∀ x, ∀ v ∈ W₁, ρ x v ∈ W₁) → (∀ x, ∀ v ∈ W₂, ρ x v ∈ W₂) →
    W₁ ⊔ W₂ = H → W₁ ⊓ W₂ = ⊥ → W₁ = ⊥ ∨ W₂ = ⊥

/-- Definition 3.1.7: `A` is biconnected if the trivial ∗-representations of both `A` (on
`(A*)_R`) and `A*` (on `(A**)_R ≅ A_R`) are indecomposable. -/
def CWHAPair.IsBiconnected (P : CWHAPair A B) : Prop :=
  IsIndecomposableOn P.trivRep P.hB.AR ∧ IsIndecomposableOn P.swap.trivRep P.hA.AR

end Biconnected

end HaagDuality2D


