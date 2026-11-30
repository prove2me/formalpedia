-- Prove2me | Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:51:15.868117+00:00
-- url     : https://prove2.me/theorems/805d3c72-772a-4abc-97f6-633a52f58351
-- title:
--   Span Eq Top Iff Dense
-- statement:
--   Definitions and structural lemmas for Span Eq Top Iff Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopIffDense.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.Morita
structure MatrixUnits (R : Type*) [CommRing R] (N : Type*) [AddCommGroup N] [Module R N]
    (ι : Type*) [Fintype ι] [DecidableEq ι] where

  E : ι → ι → Module.End R N
  mul_eq : ∀ i j k l, E i j * E k l = if j = k then E i l else 0
  sum_diag : ∑ i, E i i = 1
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace MatrixUnits
variable (U : MatrixUnits R N ι)
theorem apply_apply (i j k l : ι) (x : N) : U.E i j (U.E k l x) = if j = k then U.E i l x else 0 := by
  have h := LinearMap.congr_fun (U.mul_eq i j k l) x
  rw [Module.End.mul_apply] at h
  rw [h]; split_ifs <;> simp
theorem sum_apply (x : N) : ∑ i, U.E i i x = x := by
  have h := LinearMap.congr_fun U.sum_diag x
  simpa [LinearMap.sum_apply] using h
def corner (a : ι) : Submodule R N := LinearMap.range (U.E a a)
theorem mem_corner_iff (a : ι) (x : N) : x ∈ U.corner a ↔ U.E a a x = x := by
  constructor
  · rintro ⟨y, rfl⟩; rw [U.apply_apply]; simp
  · intro h; exact ⟨x, h⟩
theorem apply_mem_corner (a i : ι) (x : N) : U.E a i x ∈ U.corner a := ⟨U.E a i x, by rw [U.apply_apply]; simp⟩
def toPi (a : ι) : N ≃ₗ[R] (ι → U.corner a) where
  toFun x i := ⟨U.E a i x, U.apply_mem_corner a i x⟩
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp
  invFun v := ∑ i, U.E i a (v i)
  left_inv x := by
    simp only
    conv_rhs => rw [← U.sum_apply x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [U.apply_apply]; simp
  right_inv v := by
    ext j
    simp only [map_sum, U.apply_apply]
    simp [(U.mem_corner_iff a _).1 (v j).2]
theorem toPi_apply (a : ι) (x : N) (i : ι) : ((U.toPi a x) i : N) = U.E a i x := rfl
theorem toPi_symm_apply (a : ι) (v : ι → U.corner a) : (U.toPi a).symm v = ∑ i, U.E i a (v i) := rfl
theorem toPi_E (a i j : ι) (x : N) : U.toPi a (U.E i j x) = Pi.single i (U.toPi a x j) := by
  ext k
  rw [toPi_apply, U.apply_apply]
  by_cases h : k = i
  · subst h; simp [toPi_apply]
  · simp [h, Pi.single_apply]
end MatrixUnits
def stdUnits (M : Type*) [AddCommGroup M] [Module R M] : MatrixUnits R (ι → M) ι where
  E i j := LinearMap.single R (fun _ => M) i ∘ₗ LinearMap.proj j
  mul_eq i j k l := by
    ext x m
    by_cases h : j = k
    · subst h; simp [Pi.single_apply]
    · simp [h, Pi.single_apply]
  sum_diag := by
    ext x m
    simp [LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
end GlobalTheory.Morita
namespace GlobalTheory.Morita
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
def ofModule [Module (Matrix ι ι R) N] [IsScalarTower R (Matrix ι ι R) N] : MatrixUnits R N ι where
  E i j := Algebra.lsmul R R N (Matrix.single i j (1 : R))
  mul_eq i j k l := by
    rw [← map_mul]
    by_cases h : j = k
    · subst h; rw [Matrix.single_mul_single_same]; simp
    · rw [Matrix.single_mul_single_of_ne (h := h)]; simp [h]
  sum_diag := by
    rw [← map_sum, Matrix.sum_single_one, map_one]
end GlobalTheory.Morita
namespace GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
theorem toPi_corner (a : ι) (y : U.corner a) : U.toPi a y = Pi.single a y := by
  ext i
  rw [toPi_apply, ← (U.mem_corner_iff a _).1 y.2, U.apply_apply]
  by_cases h : i = a
  · subst h; simp [(U.mem_corner_iff i _).1 y.2]
  · simp [h, Pi.single_apply, Ne.symm h]
def IsStable (L : Submodule R N) : Prop := ∀ i j, ∀ x ∈ L, U.E i j x ∈ L
def cornerPart (a : ι) (L : Submodule R N) : Submodule R (U.corner a) := L.comap (U.corner a).subtype
def spread (a : ι) (L₀ : Submodule R (U.corner a)) : Submodule R N :=
  (Submodule.pi Set.univ fun _ => L₀).comap (U.toPi a).toLinearMap
theorem mem_cornerPart {a : ι} {L : Submodule R N} {y : U.corner a} : y ∈ U.cornerPart a L ↔ (y : N) ∈ L :=
  Iff.rfl
theorem mem_spread {a : ι} {L₀ : Submodule R (U.corner a)} {x : N} :
    x ∈ U.spread a L₀ ↔ ∀ i, U.toPi a x i ∈ L₀ := by
  simp [spread, Submodule.mem_pi]
end GlobalTheory.Morita.MatrixUnits
namespace GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
theorem mem_of_forall {L : Submodule R N} (hL : U.IsStable L) (a : ι) {x : N} (h : ∀ i, U.E a i x ∈ L) : x ∈ L := by
  rw [← (U.toPi a).symm_apply_apply x, toPi_symm_apply]
  exact L.sum_mem fun i _ => hL i a _ (h i)
theorem spread_isStable (a : ι) (L₀ : Submodule R (U.corner a)) : U.IsStable (U.spread a L₀) := by
  intro i j x hx
  rw [mem_spread] at hx ⊢
  intro k
  rw [toPi_E]
  by_cases h : k = i
  · subst h; simpa using hx j
  · simp [Pi.single_apply, h, L₀.zero_mem]
theorem cornerPart_spread (a : ι) (L₀ : Submodule R (U.corner a)) : U.cornerPart a (U.spread a L₀) = L₀ := by
  ext y
  rw [mem_cornerPart, mem_spread, toPi_corner]
  constructor
  · intro h; simpa using h a
  · intro h i
    by_cases hi : i = a
    · subst hi; simpa using h
    · simp [Pi.single_apply, hi, L₀.zero_mem]
theorem spread_cornerPart {L : Submodule R N} (hL : U.IsStable L) (a : ι) : U.spread a (U.cornerPart a L) = L := by
  ext x
  rw [mem_spread]
  constructor
  · intro h; exact U.mem_of_forall hL a fun i => h i
  · intro h i; exact hL a i x h
def latIso (a : ι) : {L : Submodule R N // U.IsStable L} ≃o Submodule R (U.corner a) where
  toFun L := U.cornerPart a L.1
  invFun L₀ := ⟨U.spread a L₀, U.spread_isStable a L₀⟩
  left_inv L := Subtype.ext (U.spread_cornerPart L.2 a)
  right_inv L₀ := U.cornerPart_spread a L₀
  map_rel_iff' {L L'} := by
    constructor
    · intro h
      show L.1 ≤ L'.1
      rw [← U.spread_cornerPart L.2 a, ← U.spread_cornerPart L'.2 a]
      intro x hx
      rw [mem_spread] at hx ⊢
      exact fun i => h (hx i)
    · intro h y hy; exact h hy
def partEquiv {L : Submodule R N} (hL : U.IsStable L) (a : ι) : L ≃ₗ[R] (ι → U.cornerPart a L) where
  toFun x i := ⟨U.toPi a x i, hL a i x x.2⟩
  map_add' x y := by ext i; simp [toPi_apply]
  map_smul' r x := by ext i; simp [toPi_apply]
  invFun v := ⟨(U.toPi a).symm fun i => (v i : U.corner a), by
    rw [toPi_symm_apply]; exact L.sum_mem fun i _ => hL i a _ (v i).2⟩
  left_inv x := by ext1; simp
  right_inv v := by ext i; simp
section semilinear
variable {σ : R →+* R} (F : N →ₛₗ[σ] N)
def cornerMap (a : ι) (hF : ∀ i j x, F (U.E i j x) = U.E i j (F x)) : U.corner a →ₛₗ[σ] U.corner a :=
  (F.domRestrict (U.corner a)).codRestrict (U.corner a) fun y => by
    rw [U.mem_corner_iff]
    simp only [LinearMap.domRestrict_apply]
    rw [← hF, (U.mem_corner_iff a _).1 y.2]
theorem cornerMap_apply (a : ι) (hF : ∀ i j x, F (U.E i j x) = U.E i j (F x)) (y : U.corner a) :
    (U.cornerMap F a hF y : N) = F y := rfl
theorem toPi_map (a : ι) (hF : ∀ i j x, F (U.E i j x) = U.E i j (F x)) (x : N) :
    U.toPi a (F x) = fun i => U.cornerMap F a hF (U.toPi a x i) := by
  ext i; simp [toPi_apply, cornerMap_apply, hF]
end semilinear
end GlobalTheory.Morita.MatrixUnits
namespace GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
end GlobalTheory.Morita.MatrixUnits
namespace GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
section extend
variable {σ : R →+* R}
def extend (a : ι) (F₀ : U.corner a →ₛₗ[σ] U.corner a) : N →ₛₗ[σ] N where
  toFun x := ∑ i, U.E i a (F₀ (U.toPi a x i))
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum]
theorem toPi_extend (a : ι) (F₀ : U.corner a →ₛₗ[σ] U.corner a) (x : N) :
    U.toPi a (U.extend a F₀ x) = fun i => F₀ (U.toPi a x i) := by
  rw [show U.extend a F₀ x = (U.toPi a).symm (fun i => F₀ (U.toPi a x i)) from rfl,
    LinearEquiv.apply_symm_apply]
theorem extend_comm (a : ι) (F₀ : U.corner a →ₛₗ[σ] U.corner a) :
    ∀ i j x, U.extend a F₀ (U.E i j x) = U.E i j (U.extend a F₀ x) := by
  intro i j x
  apply (U.toPi a).injective
  rw [toPi_extend, toPi_E, toPi_E, toPi_extend]
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [Pi.single_apply, h]
theorem cornerMap_extend (a : ι) (F₀ : U.corner a →ₛₗ[σ] U.corner a) :
    U.cornerMap (U.extend a F₀) a (U.extend_comm a F₀) = F₀ := by
  ext y
  rw [cornerMap_apply]
  apply (U.toPi a).injective
  rw [toPi_extend, toPi_corner, toPi_corner]
  funext k
  by_cases h : k = a
  · subst h; simp
  · simp [Pi.single_apply, h]
theorem extend_cornerMap (a : ι) (F : N →ₛₗ[σ] N) (hF : ∀ i j x, F (U.E i j x) = U.E i j (F x)) :
    U.extend a (U.cornerMap F a hF) = F := by
  ext x
  apply (U.toPi a).injective
  rw [toPi_extend, U.toPi_map F a hF]
def semilinearEquiv (a : ι) :
    {F : N →ₛₗ[σ] N // ∀ i j x, F (U.E i j x) = U.E i j (F x)} ≃ (U.corner a →ₛₗ[σ] U.corner a) where
  toFun F := U.cornerMap F.1 a F.2
  invFun F₀ := ⟨U.extend a F₀, U.extend_comm a F₀⟩
  left_inv F := Subtype.ext (U.extend_cornerMap a F.1 F.2)
  right_inv F₀ := U.cornerMap_extend a F₀
end extend
end GlobalTheory.Morita.MatrixUnits
namespace GlobalTheory.Morita
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
def stdCornerEquiv (M : Type*) [AddCommGroup M] [Module R M] (a : ι) :
    (stdUnits (R := R) (ι := ι) M).corner a ≃ₗ[R] M where
  toFun v := (v : ι → M) a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ⟨Pi.single a m, (MatrixUnits.mem_corner_iff _ _ _).2 (by ext i; simp [stdUnits, Pi.single_apply])⟩
  left_inv v := by
    have h := ((stdUnits (R := R) (ι := ι) M).mem_corner_iff a v).1 v.2
    apply Subtype.ext
    conv_rhs => rw [← h]
    ext i; simp [stdUnits]
  right_inv m := by simp
end GlobalTheory.Morita
namespace GlobalTheory.Morita
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
end GlobalTheory.Morita
universe w
namespace GlobalTheory.Morita
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
example : (Pi.single 0 1 : Fin 2 → ℤ) ∈ (stdUnits (R := ℤ) (ι := Fin 2) ℤ).corner 0 ∧ (Pi.single 0 1 : Fin 2 → ℤ) ≠ 0 := by
  refine ⟨(MatrixUnits.mem_corner_iff _ _ _).2 ?_, ?_⟩
  · ext i; fin_cases i <;> simp [stdUnits]
  · intro h; have := congrFun h 0; simp at this
end GlobalTheory.Morita


