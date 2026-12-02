-- Prove2me | Definitions.hex_f6.hex_c8.Def_HodgeComputerFPT_ResidueLaw_P3Base
-- name    : HodgeComputerFPT_ResidueLaw_P3Base
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:22:39.557442+00:00
-- url     : https://prove2.me/theorems/f6c887b0-47d4-5d19-8ce4-548446a788c8
-- title:
--   HodgeComputer definitions: ResidueLaw P3Base
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ResidueLaw_P3Base` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptResidueLaw.lean

import Definitions.hex_43.hex_44.Def_HodgeComputerFPT_ResidueLaw_Laurent3API
import Definitions.hex_f9.hex_33.Def_HodgeComputerFPT_CyclicHomotopyAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

section P3BaseDefs

variable (K : Type u) [Field K] [CharZero K]

lemma projBasicOpenSecEquiv_awayEquivOfEq {R A : Type u} [CommRing R] [CommRing A]
    {σ : Type u} [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (e₀ : R ≃+* 𝒜 0)
    {m : ℕ} {x y : A} (hx : x ∈ 𝒜 m) (hy : y ∈ 𝒜 m) (hm : 0 < m) (hxy : x = y)
    (z : ProjSecAway e₀ x) :
    projBasicOpenSecEquiv e₀ hy hm (awayEquivOfEq (𝒜 := 𝒜) hxy z : ProjSecAway e₀ y) =
      secRes (sProj e₀) (le_of_eq (congrArg (Proj.basicOpen 𝒜) hxy.symm))
        (projBasicOpenSecEquiv e₀ hx hm z) := by
  subst hxy
  change projBasicOpenSecEquiv e₀ hx hm z =
    secRes (sProj e₀) (le_refl _) (projBasicOpenSecEquiv e₀ hx hm z)
  rw [secRes_id]; rfl

lemma away_cast_map_mk {A : Type u} [CommRing A] {σA : Type u} [SetLike σA A]
    [AddSubgroupClass σA A] (𝒜 : ℕ → σA) [GradedRing 𝒜] (φ : 𝒜 →+*ᵍ 𝒜)
    {d : ℕ} {f y : A} (hf : f ∈ 𝒜 d) (hy : y ∈ 𝒜 d) (hfy : φ f = y)
    {n : ℕ} (a : A) (ha : a ∈ 𝒜 (n • d)) :
    awayEquivOfEq (𝒜 := 𝒜) hfy
      (HomogeneousLocalization.Away.map φ f (HomogeneousLocalization.Away.mk 𝒜 hf n a ha)) =
    HomogeneousLocalization.Away.mk 𝒜 hy n (φ a) (φ.map_mem ha) := by
  subst hfy
  apply HomogeneousLocalization.val_injective
  simp [awayEquivOfEq, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]

lemma fin_iInf_succ {α : Type*} [CompleteLattice α] {n : ℕ} (U : Fin (n + 1 + 1) → α) :
    (⨅ k : Fin (n + 1 + 1), U k) = U 0 ⊓ ⨅ k : Fin (n + 1), U k.succ := by
  refine le_antisymm (le_inf (iInf_le U 0) (le_iInf fun k => iInf_le U k.succ)) ?_
  refine le_iInf fun k => Fin.cases inf_le_left (fun k' => inf_le_right.trans (iInf_le (fun j => U j.succ) k')) k

lemma iInf_fin_one {α : Type*} [CompleteLattice α] (U : Fin 1 → α) :
    (⨅ k : Fin 1, U k) = U 0 :=
  le_antisymm (iInf_le U 0) (le_iInf fun k => by rw [Fin.eq_zero k])

/-- Standard 4-tuple `(0, 1, 2, 3)` typed as `Fin 4 → Fin (p3StdCover K).m` so `(p3StdCover K).inter`
stays type-correct under `implicit` transparency. -/
def p3Id4 (K : Type u) [CommRing K] : Fin 4 → Fin (p3StdCover K).m := fun k => ⟨k.1, k.2⟩

/-- Degree-3 polynomial `x₁ x₂ x₃`. -/
abbrev x123Poly : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3

omit [CharZero K] in
lemma x123Poly_mem : x123Poly K ∈ P3Grad K 3 := by
  have h1 := SetLike.mul_mem_graded (mem_P3Grad_X K 1) (mem_P3Grad_X K 2)
  exact SetLike.mul_mem_graded h1 (mem_P3Grad_X K 3)

omit [CharZero K] in
lemma x0123Poly_mem : MvPolynomial.X 0 * x123Poly K ∈ P3Grad K 4 :=
  SetLike.mul_mem_graded (mem_P3Grad_X K 0) (x123Poly_mem K)

/-- Canonical `K`-algebra inclusion `ProjSecAway (p3ZeroEquiv K) G →ₐ[K] Localization.Away G`. -/
def projSecToLocAway (G : MvPolynomial (Fin 4) K) :
    ProjSecAway (p3ZeroEquiv K) G →ₐ[K] Localization.Away G where
  toRingHom := ProjSecAway.valHom (p3ZeroEquiv K) G
  commutes' _ := rfl

end P3BaseDefs

/-- Bundled P3 dehomogenization, localization-away, and 4-open intersection lemmas. -/
structure ResidueLawP3BaseProp : Prop where
  p3AwayEquivPoly_symm_dehomog : ∀ (K : Type u) [Field K] [CharZero K] (i : Fin 4) {d : ℕ}
    (P : MvPolynomial (Fin 4) K) (hP : P ∈ P3Grad K d),
    (p3AwayEquivPoly K i).symm (dehomogPoly K i P) =
      ProjSecAway.mk (p3ZeroEquiv K) (mem_P3Grad_X K i) d P
        (by simpa [smul_eq_mul, mul_one] using hP)
  isLocalization_away_p3XiG : ∀ (K : Type u) [Field K] [CharZero K] (i : Fin 4) {e : ℕ}
    (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e),
    let f : MvPolynomial (Fin 3) K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      (projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
    letI := f.toRingHom.toAlgebra
    IsLocalization.Away (dehomogPoly K i G) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
  p3StdCover_inter_id_eq : ∀ (K : Type u) [Field K] [CharZero K],
    (p3StdCover K).inter (p3Id4 K) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K)

end FptResidueLaw


