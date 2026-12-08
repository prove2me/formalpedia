-- Prove2me | Definitions.hex_fe.hex_80.Def_ZSZLPCodes_ZSZGroup
-- name    : ZSZLPCodes_ZSZGroup
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:42.143309+00:00
-- url     : https://prove2.me/theorems/fe803bbf-6920-55a1-9e8e-a0cf4e3565cb
-- title:
--   The ZSZ group $\mathbb Z_{\ell_1}\rtimes_q\mathbb Z_{\ell_2}$ and the dihedral group $\mathbb Z_{\ell_1}\rtimes_{\ell_1-1}\mathbb Z_2$
-- statement:
--   For integers $\ell_1,\ell_2\ge1$ and $q$ with $q^{\ell_2}\equiv1\pmod{\ell_1}$, the ZSZ group of eq. (5) is
--   $$\mathrm{ZSZ}_{\ell_1,\ell_2,q}=\mathbb Z_{\ell_1}\rtimes_q\mathbb Z_{\ell_2}=\langle x,y\mid x^{\ell_1}=y^{\ell_2}=yxy^{-1}x^{-q}=1\rangle,$$
--   the semidirect product in which $y^j$ acts on $\mathbb Z_{\ell_1}=\langle x\rangle$ by $x\mapsto x^{q^j}$; it has order $\ell_1\ell_2$. The elements $x$ and $y$ are its generators, and $yxy^{-1}=x^q$. The **dihedral group** of Corollary C.6 is $\mathrm{ZSZ}_{\ell_1,2,\ell_1-1}$, of order $2\ell_1$ ($q=\ell_1-1$ always satisfies $q^2\equiv1$).
--
--   **Formalization Note** Built as Mathlib's `SemidirectProduct` of `Multiplicative (ZMod ℓ₁)` by `Multiplicative (ZMod ℓ₂)`; the action of $y^j$ is multiplication by $q^j$ on $\mathbb Z/\ell_1$. The hypothesis $q^{\ell_2}\equiv1$ is an argument of the definition (it makes the action well defined), and $\ell_1,\ell_2\ge1$ are `NeZero` instances.
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Section 2.2, eq. (5), p. 10; Corollary C.6, p. 54

import Mathlib

namespace ZSZLPCodes

/-!
# The ZSZ group `ZSZ_{ℓ₁,ℓ₂,q} = Z_{ℓ₁} ⋊_q Z_{ℓ₂}`

arXiv:2607.27644v1, Section 2.2, eq. (5) (p. 10).

For integers `ℓ₁, ℓ₂ ≥ 1` and `q` with `q^{ℓ₂} ≡ 1 (mod ℓ₁)`,
`Z_{ℓ₁} ⋊_q Z_{ℓ₂} = ⟨x, y | x^{ℓ₁} = y^{ℓ₂} = y x y⁻¹ x^{-q} = 1⟩`, the semidirect product in which
the generator `y` of `Z_{ℓ₂}` acts on `Z_{ℓ₁} = ⟨x⟩` by `x ↦ x^q`. Here `Z_m = Multiplicative (ZMod m)`
and the action of `y^j` is multiplication by `q^j` on `ZMod ℓ₁`; Mathlib's `SemidirectProduct`
then satisfies `y x y⁻¹ = x^q`. `ℓ₁, ℓ₂ ≥ 1` is carried as `[NeZero ℓ₁] [NeZero ℓ₂]`.
-/

/-- Multiplication by a unit `u` of `ZMod n`, as an automorphism of `Z_n = Multiplicative (ZMod n)`. -/
def scaleAut {n : ℕ} (u : (ZMod n)ˣ) : MulAut (Multiplicative (ZMod n)) where
  toFun x := Multiplicative.ofAdd ((u : ZMod n) * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * Multiplicative.toAdd x)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_mul' x y := by simp [mul_add]

/-- `u ↦ (multiplication by u)` as a homomorphism `(ZMod n)ˣ →* Aut(Z_n)`. -/
def scaleHom (n : ℕ) : (ZMod n)ˣ →* MulAut (Multiplicative (ZMod n)) where
  toFun := scaleAut
  map_one' := by ext x; simp [scaleAut]
  map_mul' u v := by ext x; simp [scaleAut, mul_assoc]

/-- The twist `q` as a unit of `ZMod ℓ₁` (it is a unit because `q^{ℓ₂} = 1` with `ℓ₂ ≠ 0`). -/
def twistUnit (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₂] (q : ℤ) (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1) : (ZMod ℓ₁)ˣ :=
  Units.ofPowEqOne (q : ZMod ℓ₁) ℓ₂ hq (NeZero.ne ℓ₂)

lemma twistUnit_pow (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₂] (q : ℤ) (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1) :
    twistUnit ℓ₁ ℓ₂ q hq ^ ℓ₂ = 1 := by
  ext; simp [twistUnit]

/-- `y^j ↦ q^j`: the homomorphism `Z_{ℓ₂} →* (ZMod ℓ₁)ˣ` (well defined since `q^{ℓ₂} = 1`). -/
def twistHom (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₂] (q : ℤ) (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1) :
    Multiplicative (ZMod ℓ₂) →* (ZMod ℓ₁)ˣ :=
  AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift ℓ₂ ⟨zmultiplesHom (Additive (ZMod ℓ₁)ˣ) (Additive.ofMul (twistUnit ℓ₁ ℓ₂ q hq)), by
      change ((ℓ₂ : ℤ) • Additive.ofMul (twistUnit ℓ₁ ℓ₂ q hq)) = 0
      rw [natCast_zsmul, ← ofMul_pow, twistUnit_pow]
      rfl⟩)

/-- The action `φ : Z_{ℓ₂} →* Aut(Z_{ℓ₁})`, `y^j ↦ (x ↦ x^{q^j})`. -/
def zszAction (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₂] (q : ℤ) (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1) :
    Multiplicative (ZMod ℓ₂) →* MulAut (Multiplicative (ZMod ℓ₁)) :=
  (scaleHom ℓ₁).comp (twistHom ℓ₁ ℓ₂ q hq)

/-- The ZSZ group `ZSZ_{ℓ₁,ℓ₂,q} = Z_{ℓ₁} ⋊_q Z_{ℓ₂}` of eq. (5), of order `ℓ₁ ℓ₂`. -/
abbrev ZSZ (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₂] (q : ℤ) (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1) : Type :=
  Multiplicative (ZMod ℓ₁) ⋊[zszAction ℓ₁ ℓ₂ q hq] Multiplicative (ZMod ℓ₂)

noncomputable instance (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₁] [NeZero ℓ₂] (q : ℤ)
    (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1) : Fintype (ZSZ ℓ₁ ℓ₂ q hq) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- The generator `x` of `Z_{ℓ₁}` in `ZSZ_{ℓ₁,ℓ₂,q}`. -/
def zszX (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₂] (q : ℤ) (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1) : ZSZ ℓ₁ ℓ₂ q hq :=
  SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- The generator `y` of `Z_{ℓ₂}` in `ZSZ_{ℓ₁,ℓ₂,q}`. -/
def zszY (ℓ₁ ℓ₂ : ℕ) [NeZero ℓ₂] (q : ℤ) (hq : (q : ZMod ℓ₁) ^ ℓ₂ = 1) : ZSZ ℓ₁ ℓ₂ q hq :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- `q = ℓ₁ − 1` satisfies `q² ≡ 1 (mod ℓ₁)`: the dihedral parameters of Corollary C.6. -/
lemma dihedral_twist (ℓ₁ : ℕ) : (((ℓ₁ : ℤ) - 1 : ℤ) : ZMod ℓ₁) ^ 2 = 1 := by
  push_cast
  simp

/-- The dihedral group `Z_{ℓ₁} ⋊_{ℓ₁−1} Z_2 = ZSZ_{ℓ₁,2,ℓ₁−1}` of order `2ℓ₁` (Corollary C.6). -/
abbrev DihedralZSZ (ℓ₁ : ℕ) : Type := ZSZ ℓ₁ 2 ((ℓ₁ : ℤ) - 1) (dihedral_twist ℓ₁)

end ZSZLPCodes


