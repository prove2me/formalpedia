-- Prove2me | Definitions.hex_04.hex_64.Def_HodgeComputerFPT_PurityThreefold_CyclicBasis
-- name    : HodgeComputerFPT_PurityThreefold_CyclicBasis
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:47:21.660088+00:00
-- url     : https://prove2.me/theorems/0464e96a-cf4a-5e00-b6c4-f955449ece58
-- title:
--   HodgeComputer definitions: PurityThreefold CyclicBasis
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityThreefold_CyclicBasis` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_85.hex_8f.Def_HodgeComputerFPT_PurityThreefold_CyclicRing

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

namespace CyclicAffine3

variable {K : Type u} [CommRing K] {h : Poly3 K}

def powEl {A : Type u} [CommMonoid A] (s : A) (n : ℕ) : Submonoid.powers s :=
  ⟨s ^ n, ⟨n, rfl⟩⟩

private lemma coe_powEl {A : Type u} [CommMonoid A] (s : A) (n : ℕ) :
    ((powEl s n : Submonoid.powers s) : A) = s ^ n :=
  rfl

private lemma powEl_mul {A : Type u} [CommMonoid A] (s : A) (m n : ℕ) :
    powEl s m * powEl s n = powEl s (m + n) := by
  apply Subtype.ext; exact (pow_add s m n).symm

private lemma powEl_zero {A : Type u} [CommMonoid A] (s : A) :
    powEl s 0 = 1 := by
  apply Subtype.ext; exact pow_zero s

/-- For any `s : Poly3 K`, `Localization.Away (ofBase s) (CyclicAffine3 K h)` is a free
`Localization.Away s`-module of rank 3 with basis `![1, uGen, uGen ^ 2]`. -/
@[instance_reducible]
def awayBaseAlg (s : Poly3 K) :
    Algebra (Localization.Away s) (Localization.Away (ofBase (h := h) s)) :=
  (IsLocalization.Away.lift s (g := (awayMap (ofBase (h := h) s)).comp ofBaseHom)
    (by
      change IsUnit (awayMap (ofBase (h := h) s) (ofBase s))
      exact IsLocalization.Away.algebraMap_isUnit (ofBase (h := h) s))).toAlgebra

lemma awayBaseAlg_algebraMap_mk (s : Poly3 K) (p : Poly3 K) (n : ℕ) :
    let _ := awayBaseAlg (h := h) s
    algebraMap (Localization.Away s) (Localization.Away (ofBase (h := h) s))
      (Localization.mk p (powEl s n)) =
      Localization.mk (ofBase (h := h) p) (powEl (ofBase (h := h) s) n) := by
  let _ := awayBaseAlg (h := h) s
  have hlift : ∀ q : Poly3 K,
      algebraMap (Localization.Away s) (Localization.Away (ofBase (h := h) s)) (awayMap s q) =
        awayMap (ofBase (h := h) s) (ofBase q) := fun q =>
    IsLocalization.Away.lift_eq s _ q
  have hmk : Localization.mk p (powEl s n) * awayMap s (s ^ n) = awayMap s p := by
    change Localization.mk p (powEl s n) * Localization.mk (s ^ n) 1 = Localization.mk p 1
    rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by change 1 * (1 * (p * s ^ n)) = 1 * (s ^ n * p); ring⟩
  have h1 : algebraMap (Localization.Away s) (Localization.Away (ofBase (h := h) s))
      (Localization.mk p (powEl s n)) *
        awayMap (ofBase (h := h) s) (ofBase (s ^ n)) =
      awayMap (ofBase (h := h) s) (ofBase p) := by
    rw [← hlift (s ^ n), ← map_mul, hmk, hlift p]
  have h2 : Localization.mk (ofBase (h := h) p) (powEl (ofBase (h := h) s) n) *
      awayMap (ofBase (h := h) s) (ofBase (s ^ n)) =
      awayMap (ofBase (h := h) s) (ofBase p) := by
    rw [map_pow]
    change Localization.mk (ofBase (h := h) p) (powEl (ofBase (h := h) s) n) *
      Localization.mk ((ofBase (h := h) s) ^ n) 1 = Localization.mk (ofBase (h := h) p) 1
    rw [Localization.mk_mul, mul_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by
      change 1 * (1 * (ofBase p * (ofBase s) ^ n)) = 1 * ((ofBase s) ^ n * ofBase p); ring⟩
  have hu : IsUnit (awayMap (ofBase (h := h) s) (ofBase (s ^ n))) := by
    rw [map_pow, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (ofBase (h := h) s)).pow n
  exact hu.mul_right_cancel (h1.trans h2.symm)

private lemma loc_add_mk_powEl {A : Type*} [CommRing A] (s a b : A) (n₁ n₂ : ℕ) :
    (Localization.mk a (powEl s n₁) : Localization.Away s) +
      Localization.mk b (powEl s n₂) =
    Localization.mk (s ^ n₂ * a + s ^ n₁ * b) (powEl s (n₁ + n₂)) := by
  rw [Localization.add_mk, powEl_mul]
  change Localization.mk (s ^ n₁ * b + s ^ n₂ * a) _ = _
  rw [add_comm]

private def basis3AwayCoordFun (s : Poly3 K) (k : Fin 3)
    (z : Localization.Away (ofBase (h := h) s)) : Localization.Away s :=
  let C := CyclicAffine3 K h
  have hden : ∀ y : Submonoid.powers (ofBase (h := h) s), ∃ n : ℕ, (y : C) = (ofBase s) ^ n :=
    fun y => by rcases y.2 with ⟨n, hn⟩; exact ⟨n, hn.symm⟩
  Localization.liftOn z
    (fun x y =>
      let n := Classical.choose (hden y)
      Localization.mk (![x.p0, x.p1, x.p2] k) (powEl s n))
    (by
      intro x₁ x₂ y₁ y₂ hr
      rcases Localization.r_iff_exists.mp hr with ⟨⟨_, m, rfl⟩, hEq⟩
      set n₁ := Classical.choose (hden y₁)
      set n₂ := Classical.choose (hden y₂)
      have hy₁ : (y₁ : C) = (ofBase s) ^ n₁ := Classical.choose_spec (hden y₁)
      have hy₂ : (y₂ : C) = (ofBase s) ^ n₂ := Classical.choose_spec (hden y₂)
      change (ofBase s) ^ m * ((y₂ : C) * x₁) = (ofBase s) ^ m * ((y₁ : C) * x₂) at hEq
      rw [hy₁, hy₂] at hEq
      have hpow : ∀ (e : ℕ) (x : CyclicAffine3 K h),
          ((ofBase (h := h) s) ^ e * x).p0 = s ^ e * x.p0 ∧
          ((ofBase (h := h) s) ^ e * x).p1 = s ^ e * x.p1 ∧
          ((ofBase (h := h) s) ^ e * x).p2 = s ^ e * x.p2 := fun e x => by
        have hof : (ofBase (h := h) s) ^ e = ofBase (s ^ e) := (map_pow _ _ _).symm
        rw [hof]
        exact ⟨by simp only [mul_p0, ofBase_p0, ofBase_p1, ofBase_p2]; ring,
               by simp only [mul_p1, ofBase_p0, ofBase_p1, ofBase_p2]; ring,
               by simp only [mul_p2, ofBase_p0, ofBase_p1, ofBase_p2]; ring⟩
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨powEl s m, ?_⟩
      change s ^ m * (s ^ n₂ * ![x₁.p0, x₁.p1, x₁.p2] k) =
        s ^ m * (s ^ n₁ * ![x₂.p0, x₂.p1, x₂.p2] k)
      fin_cases k
      · have h0 := congrArg CyclicAffine3.p0 hEq
        simp only [(hpow _ _).1] at h0; exact h0
      · have h1 := congrArg CyclicAffine3.p1 hEq
        simp only [(hpow _ _).2.1] at h1; exact h1
      · have h2 := congrArg CyclicAffine3.p2 hEq
        simp only [(hpow _ _).2.2] at h2; exact h2)

private lemma basis3AwayCoordFun_mk (s : Poly3 K) (k : Fin 3) (x : CyclicAffine3 K h) (n : ℕ) :
    basis3AwayCoordFun (h := h) s k (Localization.mk x (powEl (ofBase (h := h) s) n)) =
      Localization.mk (![x.p0, x.p1, x.p2] k) (powEl s n) := by
  dsimp only [basis3AwayCoordFun]
  rw [Localization.liftOn_mk]
  have hden : ∀ y : Submonoid.powers (ofBase (h := h) s),
      ∃ m : ℕ, (y : CyclicAffine3 K h) = (ofBase s) ^ m :=
    fun y => by rcases y.2 with ⟨m, hm⟩; exact ⟨m, hm.symm⟩
  set n' := Classical.choose (hden (powEl (ofBase (h := h) s) n))
  have hn' : (ofBase (h := h) s) ^ n = (ofBase s) ^ n' :=
    Classical.choose_spec (hden (powEl (ofBase (h := h) s) n))
  have hpow_eq : s ^ n = s ^ n' := by
    have h0 := congrArg CyclicAffine3.p0 hn'
    simpa only [← map_pow, ofBase_p0] using h0
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  change 1 * (s ^ n * _) = 1 * (s ^ n' * _)
  rw [hpow_eq]

/-- Free `Localization.Away s`-basis `![1, uGen, uGen ^ 2]` of `Localization.Away (ofBase s)`. -/
def basis3Away (s : Poly3 K) :
    let _ := awayBaseAlg (h := h) s
    Module.Basis (Fin 3) (Localization.Away s) (Localization.Away (ofBase (h := h) s)) := by
  let _ := awayBaseAlg (h := h) s
  let A_s := Localization.Away s
  let C := CyclicAffine3 K h
  let C_s := Localization.Away (ofBase (h := h) s)
  have hden : ∀ y : Submonoid.powers (ofBase (h := h) s), ∃ n : ℕ, (y : C) = (ofBase s) ^ n :=
    fun y => by rcases y.2 with ⟨n, hn⟩; exact ⟨n, hn.symm⟩
  let coordFun : Fin 3 → C_s → A_s := basis3AwayCoordFun (h := h) s
  have hcoord_mk : ∀ (k : Fin 3) (x : C) (n : ℕ),
      coordFun k (Localization.mk x (powEl (ofBase (h := h) s) n)) =
        Localization.mk (![x.p0, x.p1, x.p2] k) (powEl s n) :=
    basis3AwayCoordFun_mk (h := h) s
  let toFun : C_s →ₗ[A_s] (Fin 3 → A_s) :=
    { toFun := fun z k => coordFun k z
      map_add' := fun z₁ z₂ => by
        refine Localization.induction_on₂ z₁ z₂ fun p₁ p₂ => ?_
        rcases p₁ with ⟨x₁, y₁⟩; rcases p₂ with ⟨x₂, y₂⟩
        obtain ⟨n₁, hn₁⟩ := hden y₁; obtain ⟨n₂, hn₂⟩ := hden y₂
        have hy₁ : y₁ = powEl (ofBase (h := h) s) n₁ := Subtype.ext hn₁
        have hy₂ : y₂ = powEl (ofBase (h := h) s) n₂ := Subtype.ext hn₂
        subst hy₁; subst hy₂
        ext k
        change coordFun k (Localization.mk x₁ (powEl (ofBase (h := h) s) n₁) +
            Localization.mk x₂ (powEl (ofBase (h := h) s) n₂)) =
          coordFun k (Localization.mk x₁ (powEl (ofBase (h := h) s) n₁)) +
          coordFun k (Localization.mk x₂ (powEl (ofBase (h := h) s) n₂))
        rw [Localization.add_mk, powEl_mul, hcoord_mk, hcoord_mk, hcoord_mk, loc_add_mk_powEl]
        refine congrArg (fun a => Localization.mk a (powEl s (n₁ + n₂))) ?_
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl <;>
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, coe_powEl,
            add_p0, add_p1, add_p2, ← map_pow, mul_p0, mul_p1, mul_p2, ofBase_p0, ofBase_p1,
            ofBase_p2]; ring)
      map_smul' := fun a z => by
        refine Localization.induction_on a fun p₁ => Localization.induction_on z fun p₂ => ?_
        rcases p₁ with ⟨q, y₁⟩; rcases p₂ with ⟨x, y₂⟩
        obtain ⟨n₁, hn₁⟩ := y₁.2; obtain ⟨n₂, hn₂⟩ := hden y₂
        have hy₁ : y₁ = powEl s n₁ := Subtype.ext hn₁.symm
        have hy₂ : y₂ = powEl (ofBase (h := h) s) n₂ := Subtype.ext hn₂
        subst hy₁; subst hy₂
        ext k
        change coordFun k (algebraMap A_s C_s (Localization.mk q (powEl s n₁)) *
            Localization.mk x (powEl (ofBase (h := h) s) n₂)) =
          Localization.mk q (powEl s n₁) *
            coordFun k (Localization.mk x (powEl (ofBase (h := h) s) n₂))
        rw [awayBaseAlg_algebraMap_mk, Localization.mk_mul, powEl_mul, hcoord_mk, hcoord_mk,
          Localization.mk_mul, powEl_mul]
        refine congrArg (fun a => Localization.mk a (powEl s (n₁ + n₂))) ?_
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl <;>
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            mul_p0, mul_p1, mul_p2, ofBase_p0, ofBase_p1, ofBase_p2]; ring) }
  let invFun : (Fin 3 → A_s) →ₗ[A_s] C_s :=
    { toFun := fun v =>
        v 0 • (1 : C_s) + v 1 • awayMap (ofBase (h := h) s) uGen +
        v 2 • awayMap (ofBase (h := h) s) (uGen ^ 2)
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have hleft : invFun.comp toFun = LinearMap.id := by
    apply LinearMap.ext; intro z
    refine Localization.induction_on z fun p => ?_
    rcases p with ⟨x, y⟩
    obtain ⟨n, hn⟩ := hden y
    have hy : y = powEl (ofBase (h := h) s) n := Subtype.ext hn
    subst hy
    change coordFun 0 (Localization.mk x (powEl (ofBase (h := h) s) n)) • (1 : C_s) +
        coordFun 1 (Localization.mk x (powEl (ofBase (h := h) s) n)) •
          awayMap (ofBase s) uGen +
        coordFun 2 (Localization.mk x (powEl (ofBase (h := h) s) n)) •
          awayMap (ofBase s) (uGen ^ 2) =
      Localization.mk x (powEl (ofBase (h := h) s) n)
    simp only [hcoord_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Algebra.smul_def, mul_one]
    rw [awayBaseAlg_algebraMap_mk, awayBaseAlg_algebraMap_mk, awayBaseAlg_algebraMap_mk]
    have hmk_u : ∀ (q : Poly3 K) (w : C),
        Localization.mk (ofBase q) (powEl (ofBase (h := h) s) n) *
          awayMap (ofBase s) w =
          Localization.mk (ofBase q * w) (powEl (ofBase (h := h) s) n) :=
      fun q w => by
        change Localization.mk (ofBase q) _ * Localization.mk w 1 = _
        rw [Localization.mk_mul, mul_one]
    rw [hmk_u x.p1 uGen, hmk_u x.p2 (uGen ^ 2), Localization.add_mk_self, Localization.add_mk_self,
      ← x.eq_decomp]
  have hright : toFun.comp invFun = LinearMap.id := by
    apply LinearMap.ext; intro v; ext k
    change coordFun k (v 0 • (1 : C_s) + v 1 • awayMap (ofBase s) uGen +
        v 2 • awayMap (ofBase s) (uGen ^ 2)) = v k
    have hlin := map_add toFun (v 0 • (1 : C_s) + v 1 • awayMap (ofBase s) uGen)
      (v 2 • awayMap (ofBase s) (uGen ^ 2))
    have hlin2 := map_add toFun (v 0 • (1 : C_s)) (v 1 • awayMap (ofBase s) uGen)
    have hmk0 : ∀ w : C, awayMap (ofBase (h := h) s) w =
        Localization.mk w (powEl (ofBase (h := h) s) 0) := fun w => by
      rw [powEl_zero]; rfl
    have hmkA1 : Localization.mk (1 : Poly3 K) (1 : Submonoid.powers s) = (1 : A_s) :=
      map_one (awayMap s)
    have hmkA0 : Localization.mk (0 : Poly3 K) (1 : Submonoid.powers s) = (0 : A_s) :=
      map_zero (awayMap s)
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    have h0 : coordFun k (1 : C_s) = if k = 0 then 1 else 0 := by
      rw [← map_one (awayMap (ofBase (h := h) s)), hmk0, hcoord_mk, powEl_zero]
      rcases hk_cases with rfl | rfl | rfl <;> simp [hmkA1, hmkA0]
    have h1 : coordFun k (awayMap (ofBase s) uGen) = if k = 1 then 1 else 0 := by
      rw [hmk0, hcoord_mk, powEl_zero]
      rcases hk_cases with rfl | rfl | rfl <;> simp [hmkA1, hmkA0]
    have h2 : coordFun k (awayMap (ofBase s) (uGen ^ 2)) = if k = 2 then 1 else 0 := by
      rw [hmk0, hcoord_mk, powEl_zero]
      have h00 : (0 : Poly3 K) - 0 = 0 := by ring
      rcases hk_cases with rfl | rfl | rfl <;> simp [pow_two, h00, hmkA1, hmkA0]
    have hval := congrFun (hlin.trans (by rw [hlin2, map_smul, map_smul, map_smul])) k
    change coordFun k _ = _ at hval
    rw [hval]
    change v 0 * coordFun k 1 + v 1 * coordFun k (awayMap (ofBase s) uGen) +
      v 2 * coordFun k (awayMap (ofBase s) (uGen ^ 2)) = v k
    rw [h0, h1, h2]
    rcases hk_cases with rfl | rfl | rfl <;> simp
  exact Module.Basis.ofEquivFun (LinearEquiv.ofLinearMap toFun invFun hright hleft)

lemma basis3Away_apply (s : Poly3 K) (k : Fin 3) :
    basis3Away (h := h) s k =
      ![(1 : Localization.Away (ofBase (h := h) s)),
        awayMap (ofBase (h := h) s) uGen,
        (awayMap (ofBase (h := h) s) uGen) ^ 2] k := by
  let _ := awayBaseAlg (h := h) s
  unfold basis3Away
  rw [Module.Basis.coe_ofEquivFun]
  fin_cases k <;> simp [map_pow]

end CyclicAffine3

end FptCech


