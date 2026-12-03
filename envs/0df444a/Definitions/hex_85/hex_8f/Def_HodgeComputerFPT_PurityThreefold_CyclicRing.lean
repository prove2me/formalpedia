-- Prove2me | Definitions.hex_85.hex_8f.Def_HodgeComputerFPT_PurityThreefold_CyclicRing
-- name    : HodgeComputerFPT_PurityThreefold_CyclicRing
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:46:25.395582+00:00
-- url     : https://prove2.me/theorems/858f0f71-731d-5ad6-a020-8ade53bdb474
-- title:
--   HodgeComputer definitions: PurityThreefold CyclicRing
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityThreefold_CyclicRing` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_1c.hex_f3.Def_HodgeComputerFPT_PurityThreefold_Kaehler

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

@[ext]
structure CyclicAffine3 (K : Type u) [CommRing K] (h : Poly3 K) where
  p0 : Poly3 K
  p1 : Poly3 K
  p2 : Poly3 K

namespace CyclicAffine3

variable {K : Type u} [CommRing K] {h : Poly3 K}

instance : Zero (CyclicAffine3 K h) := ⟨⟨0, 0, 0⟩⟩
instance : One (CyclicAffine3 K h) := ⟨⟨1, 0, 0⟩⟩
instance : Add (CyclicAffine3 K h) := ⟨fun x y => ⟨x.p0 + y.p0, x.p1 + y.p1, x.p2 + y.p2⟩⟩
instance : Neg (CyclicAffine3 K h) := ⟨fun x => ⟨-x.p0, -x.p1, -x.p2⟩⟩
instance : Sub (CyclicAffine3 K h) := ⟨fun x y => ⟨x.p0 - y.p0, x.p1 - y.p1, x.p2 - y.p2⟩⟩
instance : Mul (CyclicAffine3 K h) :=
  ⟨fun x y =>
    ⟨x.p0 * y.p0 - h * (x.p1 * y.p2 + x.p2 * y.p1),
     x.p0 * y.p1 + x.p1 * y.p0 - h * (x.p2 * y.p2),
     x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0⟩⟩

@[simp] lemma zero_p0 : (0 : CyclicAffine3 K h).p0 = 0 := rfl
@[simp] lemma zero_p1 : (0 : CyclicAffine3 K h).p1 = 0 := rfl
@[simp] lemma zero_p2 : (0 : CyclicAffine3 K h).p2 = 0 := rfl
@[simp] lemma one_p0 : (1 : CyclicAffine3 K h).p0 = 1 := rfl
@[simp] lemma one_p1 : (1 : CyclicAffine3 K h).p1 = 0 := rfl
@[simp] lemma one_p2 : (1 : CyclicAffine3 K h).p2 = 0 := rfl
@[simp] lemma add_p0 (x y : CyclicAffine3 K h) : (x + y).p0 = x.p0 + y.p0 := rfl
@[simp] lemma add_p1 (x y : CyclicAffine3 K h) : (x + y).p1 = x.p1 + y.p1 := rfl
@[simp] lemma add_p2 (x y : CyclicAffine3 K h) : (x + y).p2 = x.p2 + y.p2 := rfl
@[simp] lemma neg_p0 (x : CyclicAffine3 K h) : (-x).p0 = -x.p0 := rfl
@[simp] lemma neg_p1 (x : CyclicAffine3 K h) : (-x).p1 = -x.p1 := rfl
@[simp] lemma neg_p2 (x : CyclicAffine3 K h) : (-x).p2 = -x.p2 := rfl
@[simp] lemma sub_p0 (x y : CyclicAffine3 K h) : (x - y).p0 = x.p0 - y.p0 := rfl
@[simp] lemma sub_p1 (x y : CyclicAffine3 K h) : (x - y).p1 = x.p1 - y.p1 := rfl
@[simp] lemma sub_p2 (x y : CyclicAffine3 K h) : (x - y).p2 = x.p2 - y.p2 := rfl
@[simp] lemma mul_p0 (x y : CyclicAffine3 K h) :
    (x * y).p0 = x.p0 * y.p0 - h * (x.p1 * y.p2 + x.p2 * y.p1) := rfl
@[simp] lemma mul_p1 (x y : CyclicAffine3 K h) :
    (x * y).p1 = x.p0 * y.p1 + x.p1 * y.p0 - h * (x.p2 * y.p2) := rfl
@[simp] lemma mul_p2 (x y : CyclicAffine3 K h) :
    (x * y).p2 = x.p0 * y.p2 + x.p1 * y.p1 + x.p2 * y.p0 := rfl

instance : CommRing (CyclicAffine3 K h) where
  add_assoc a b c := by apply CyclicAffine3.ext <;> simp [add_assoc]
  zero_add a := by apply CyclicAffine3.ext <;> simp
  add_zero a := by apply CyclicAffine3.ext <;> simp
  add_comm a b := by apply CyclicAffine3.ext <;> simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply CyclicAffine3.ext <;> (dsimp [add_p0, add_p1, add_p2, neg_p0, neg_p1, neg_p2, zero_p0, zero_p1, zero_p2]; ring)
  sub_eq_add_neg a b := by apply CyclicAffine3.ext <;> (dsimp [sub_p0, sub_p1, sub_p2, add_p0, add_p1, add_p2, neg_p0, neg_p1, neg_p2]; ring)
  mul_assoc a b c := by apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2]; ring)
  one_mul a := by apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, one_p0, one_p1, one_p2]; ring)
  mul_one a := by apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, one_p0, one_p1, one_p2]; ring)
  left_distrib a b c := by
    apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2]; ring)
  right_distrib a b c := by
    apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, add_p0, add_p1, add_p2]; ring)
  zero_mul a := by apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, zero_p0, zero_p1, zero_p2]; ring)
  mul_zero a := by apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2, zero_p0, zero_p1, zero_p2]; ring)
  mul_comm a b := by apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2]; ring)

/-- Canonical ring inclusion `Poly3 K →+* CyclicAffine3 K h`. -/
def ofBaseHom : Poly3 K →+* CyclicAffine3 K h where
  toFun p := ⟨p, 0, 0⟩
  map_one' := rfl
  map_mul' p q := by apply CyclicAffine3.ext <;> (dsimp [mul_p0, mul_p1, mul_p2]; ring)
  map_zero' := rfl
  map_add' p q := by apply CyclicAffine3.ext <;> simp

instance : Algebra (Poly3 K) (CyclicAffine3 K h) where
  algebraMap := ofBaseHom
  smul p x := ⟨p * x.p0, p * x.p1, p * x.p2⟩
  commutes' p x := by apply CyclicAffine3.ext <;> (dsimp [ofBaseHom, mul_p0, mul_p1, mul_p2]; ring)
  smul_def' p x := by apply CyclicAffine3.ext <;> (change p * _ = _; dsimp [ofBaseHom]; ring)

instance : Algebra K (CyclicAffine3 K h) where
  algebraMap := ofBaseHom.comp (algebraMap K (Poly3 K))
  smul c x := ⟨c • x.p0, c • x.p1, c • x.p2⟩
  commutes' c x := by
    apply CyclicAffine3.ext <;>
      (simp only [mul_p0, mul_p1, mul_p2, RingHom.comp_apply, ofBaseHom, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk]; ring)
  smul_def' c x := by
    apply CyclicAffine3.ext <;>
      (change c • _ = _; rw [Algebra.smul_def];
        simp only [mul_p0, mul_p1, mul_p2, RingHom.comp_apply, ofBaseHom, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk]; ring)

instance : IsScalarTower K (Poly3 K) (CyclicAffine3 K h) where
  smul_assoc c p x := by
    apply CyclicAffine3.ext <;>
      (change (c • p) * _ = c • (p * _); rw [smul_mul_assoc])

/-- Canonical `K`-algebra inclusion `Poly3 K →ₐ[K] CyclicAffine3 K h`. -/
def ofBase : Poly3 K →ₐ[K] CyclicAffine3 K h where
  __ := ofBaseHom
  commutes' _ := rfl

@[simp] lemma ofBase_p0 (p : Poly3 K) : (ofBase (h := h) p).p0 = p := rfl
@[simp] lemma ofBase_p1 (p : Poly3 K) : (ofBase (h := h) p).p1 = 0 := rfl
@[simp] lemma ofBase_p2 (p : Poly3 K) : (ofBase (h := h) p).p2 = 0 := rfl

/-- The cyclic cover generator `u = ⟨0, 1, 0⟩` satisfying `u³ = -ofBase h`. -/
def uGen : CyclicAffine3 K h := ⟨0, 1, 0⟩

@[simp] lemma uGen_p0 : (uGen (K := K) (h := h)).p0 = 0 := rfl
@[simp] lemma uGen_p1 : (uGen (K := K) (h := h)).p1 = 1 := rfl
@[simp] lemma uGen_p2 : (uGen (K := K) (h := h)).p2 = 0 := rfl

theorem uGen_cube : (uGen (K := K) (h := h)) ^ 3 = -(ofBase h) := by
  apply CyclicAffine3.ext <;> (simp only [pow_succ, pow_zero, uGen, ofBase, ofBaseHom,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    mul_p0, mul_p1, mul_p2, neg_p0, neg_p1, neg_p2, one_p0, one_p1, one_p2]; ring)

lemma eq_decomp (x : CyclicAffine3 K h) :
    x = ofBase x.p0 + ofBase x.p1 * uGen + ofBase x.p2 * uGen ^ 2 := by
  apply CyclicAffine3.ext <;> (simp only [pow_two, uGen, ofBase, ofBaseHom,
    AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    add_p0, add_p1, add_p2, mul_p0, mul_p1, mul_p2]; ring)

/-- General `K`-derivation `CyclicAffine3 K h → S` determined by a `K`-derivation `δ : Poly3 K → S`
and an image `du : S` of `uGen` satisfying `3 * u² * du = -δ h`. -/
def mkDeriv {S : Type u} [CommRing S] [Algebra K S] [Algebra (CyclicAffine3 K h) S]
    [IsScalarTower K (CyclicAffine3 K h) S]
    (δ : Poly3 K → S)
    (hδ_add : ∀ p q, δ (p + q) = δ p + δ q)
    (hδ_smul : ∀ (c : K) (p : Poly3 K), δ (c • p) = c • δ p)
    (hδ_mul : ∀ p q, δ (p * q) =
      algebraMap (CyclicAffine3 K h) S (ofBase p) * δ q +
      algebraMap (CyclicAffine3 K h) S (ofBase q) * δ p)
    (du : S)
    (hdu : (3 : S) * (algebraMap (CyclicAffine3 K h) S uGen) ^ 2 * du = -δ h) :
    Derivation K (CyclicAffine3 K h) S :=
  let ι : CyclicAffine3 K h →+* S := algebraMap (CyclicAffine3 K h) S
  let U : S := ι uGen
  have hδ_mul' : ∀ p q, δ (p * q) = ι (ofBase p) * δ q + ι (ofBase q) * δ p := hδ_mul
  have hdu' : (3 : S) * U ^ 2 * du = -δ h := hdu
  have hδ0 : δ 0 = 0 := by
    have h0 := hδ_add 0 0; rw [add_zero] at h0
    exact add_left_cancel (h0.symm.trans (add_zero _).symm)
  have hδ1 : δ 1 = 0 := by
    have h1 := hδ_mul' 1 1; rw [mul_one, map_one, map_one, one_mul] at h1
    exact add_left_cancel (h1.symm.trans (add_zero _).symm)
  have hδ_neg : ∀ p, δ (-p) = -δ p := fun p => by
    have hpp : p + -p = 0 := add_neg_cancel p
    have hn := hδ_add p (-p); rw [hpp, hδ0] at hn
    exact eq_neg_of_add_eq_zero_right hn.symm
  have hδ_sub : ∀ p q, δ (p - q) = δ p - δ q := fun p q => by
    have hpq : p - q = p + -q := sub_eq_add_neg p q
    rw [hpq, hδ_add, hδ_neg, ← sub_eq_add_neg]
  have hU3 : U ^ 3 = -(ι (ofBase h)) := by
    dsimp only [U]
    rw [← map_pow, uGen_cube, map_neg]
  have hι_decomp : ∀ x : CyclicAffine3 K h,
      ι x = ι (ofBase x.p0) + ι (ofBase x.p1) * U + ι (ofBase x.p2) * U ^ 2 := fun x => by
    conv_lhs => rw [x.eq_decomp]
    simp only [map_add, map_mul, map_pow, U]
  { toFun := fun x =>
      δ x.p0 + (δ x.p1 * U + ι (ofBase x.p1) * du) +
      (δ x.p2 * U ^ 2 + (2 : S) * (ι (ofBase x.p2) * U * du))
    map_add' := fun x y => by
      simp only [add_p0, add_p1, add_p2, hδ_add, map_add]
      ring
    map_smul' := fun c x => by
      have hsc : ∀ (p : Poly3 K), ι (ofBase (c • p)) = c • ι (ofBase p) := fun p => by
        change algebraMap (CyclicAffine3 K h) S (ofBase (c • p)) = _
        rw [map_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
          IsScalarTower.algebraMap_apply K (CyclicAffine3 K h) S]
      change δ (c • x.p0) + (δ (c • x.p1) * U + ι (ofBase (c • x.p1)) * du) +
          (δ (c • x.p2) * U ^ 2 + (2 : S) * (ι (ofBase (c • x.p2)) * U * du)) =
        c • (δ x.p0 + (δ x.p1 * U + ι (ofBase x.p1) * du) +
          (δ x.p2 * U ^ 2 + (2 : S) * (ι (ofBase x.p2) * U * du)))
      rw [hδ_smul, hδ_smul, hδ_smul, hsc, hsc]
      simp only [Algebra.smul_def]
      ring
    map_one_eq_zero' := by
      change δ 1 + (δ 0 * U + ι (ofBase 0) * du) +
        (δ 0 * U ^ 2 + (2 : S) * (ι (ofBase 0) * U * du)) = 0
      rw [hδ1, hδ0, map_zero, map_zero]; ring
    leibniz' := fun x y => by
      simp only [Algebra.smul_def]
      change δ (x * y).p0 + (δ (x * y).p1 * U + ι (ofBase (x * y).p1) * du) +
          (δ (x * y).p2 * U ^ 2 + (2 : S) * (ι (ofBase (x * y).p2) * U * du)) =
        ι x * (δ y.p0 + (δ y.p1 * U + ι (ofBase y.p1) * du) +
            (δ y.p2 * U ^ 2 + (2 : S) * (ι (ofBase y.p2) * U * du))) +
        ι y * (δ x.p0 + (δ x.p1 * U + ι (ofBase x.p1) * du) +
            (δ x.p2 * U ^ 2 + (2 : S) * (ι (ofBase x.p2) * U * du)))
      rw [hι_decomp x, hι_decomp y]
      have hι_sub : ∀ p q : Poly3 K, ι (ofBase (p - q)) = ι (ofBase p) - ι (ofBase q) := fun p q => by
        have hq0 : ofBase (h := h) (-q) + ofBase q = 0 := by
          have hnq : -q + q = 0 := neg_add_cancel q
          rw [← map_add, hnq, map_zero]
        have hpq : p - q = p + -q := sub_eq_add_neg p q
        rw [hpq, map_add, map_add, eq_neg_of_add_eq_zero_left hq0, map_neg, ← sub_eq_add_neg]
      simp only [mul_p0, mul_p1, mul_p2, hδ_sub, hδ_add, hδ_mul', hι_sub, map_add, map_mul]
      set a := ι (ofBase x.p0)
      set b := ι (ofBase x.p1)
      set c := ι (ofBase x.p2)
      set d := ι (ofBase y.p0)
      set e := ι (ofBase y.p1)
      set f := ι (ofBase y.p2)
      set a' := δ x.p0
      set b' := δ x.p1
      set c' := δ x.p2
      set d' := δ y.p0
      set e' := δ y.p1
      set f' := δ y.p2
      linear_combination
        (-(b * f' + f * b' + c * e' + e * c') - (c * f' + f * c') * U - c * f * du) * hU3 +
        (-(b * f + c * e) - c * f * U) * hdu' }

lemma mkDeriv_apply {S : Type u} [CommRing S] [Algebra K S] [Algebra (CyclicAffine3 K h) S]
    [IsScalarTower K (CyclicAffine3 K h) S]
    (δ : Poly3 K → S) (hδ_add : ∀ p q, δ (p + q) = δ p + δ q)
    (hδ_smul : ∀ (c : K) (p : Poly3 K), δ (c • p) = c • δ p)
    (hδ_mul : ∀ p q, δ (p * q) =
      algebraMap (CyclicAffine3 K h) S (ofBase p) * δ q +
      algebraMap (CyclicAffine3 K h) S (ofBase q) * δ p)
    (du : S) (hdu : (3 : S) * (algebraMap (CyclicAffine3 K h) S uGen) ^ 2 * du = -δ h)
    (x : CyclicAffine3 K h) :
    mkDeriv δ hδ_add hδ_smul hδ_mul du hdu x =
      δ x.p0 + (δ x.p1 * algebraMap (CyclicAffine3 K h) S uGen +
        algebraMap (CyclicAffine3 K h) S (ofBase x.p1) * du) +
      (δ x.p2 * (algebraMap (CyclicAffine3 K h) S uGen) ^ 2 +
        (2 : S) * (algebraMap (CyclicAffine3 K h) S (ofBase x.p2) *
          algebraMap (CyclicAffine3 K h) S uGen * du)) :=
  rfl

@[simp] lemma mkDeriv_ofBase {S : Type u} [CommRing S] [Algebra K S] [Algebra (CyclicAffine3 K h) S]
    [IsScalarTower K (CyclicAffine3 K h) S]
    (δ : Poly3 K → S) (hδ_add : ∀ p q, δ (p + q) = δ p + δ q)
    (hδ_smul : ∀ (c : K) (p : Poly3 K), δ (c • p) = c • δ p)
    (hδ_mul : ∀ p q, δ (p * q) =
      algebraMap (CyclicAffine3 K h) S (ofBase p) * δ q +
      algebraMap (CyclicAffine3 K h) S (ofBase q) * δ p)
    (du : S) (hdu : (3 : S) * (algebraMap (CyclicAffine3 K h) S uGen) ^ 2 * du = -δ h)
    (p : Poly3 K) :
    mkDeriv δ hδ_add hδ_smul hδ_mul du hdu (ofBase p) = δ p := by
  have hδ0 : δ 0 = 0 := by
    have h0 := hδ_add 0 0; rw [add_zero] at h0
    exact add_left_cancel (h0.symm.trans (add_zero _).symm)
  rw [mkDeriv_apply]
  change δ p + (δ 0 * _ + algebraMap _ S (ofBase 0) * du) +
    (δ 0 * _ + (2 : S) * (algebraMap _ S (ofBase 0) * _ * du)) = δ p
  rw [hδ0, map_zero, map_zero]; ring

@[simp] lemma mkDeriv_uGen {S : Type u} [CommRing S] [Algebra K S] [Algebra (CyclicAffine3 K h) S]
    [IsScalarTower K (CyclicAffine3 K h) S]
    (δ : Poly3 K → S) (hδ_add : ∀ p q, δ (p + q) = δ p + δ q)
    (hδ_smul : ∀ (c : K) (p : Poly3 K), δ (c • p) = c • δ p)
    (hδ_mul : ∀ p q, δ (p * q) =
      algebraMap (CyclicAffine3 K h) S (ofBase p) * δ q +
      algebraMap (CyclicAffine3 K h) S (ofBase q) * δ p)
    (du : S) (hdu : (3 : S) * (algebraMap (CyclicAffine3 K h) S uGen) ^ 2 * du = -δ h) :
    mkDeriv δ hδ_add hδ_smul hδ_mul du hdu uGen = du := by
  have hδ0 : δ 0 = 0 := by
    have h0 := hδ_add 0 0; rw [add_zero] at h0
    exact add_left_cancel (h0.symm.trans (add_zero _).symm)
  have hδ1 : δ 1 = 0 := by
    have h1 := hδ_mul 1 1; rw [mul_one, map_one, map_one, one_mul] at h1
    exact add_left_cancel (h1.symm.trans (add_zero _).symm)
  rw [mkDeriv_apply]
  change δ 0 + (δ 1 * _ + algebraMap _ S (ofBase 1) * du) +
    (δ 0 * _ + (2 : S) * (algebraMap _ S (ofBase 0) * _ * du)) = du
  rw [hδ0, hδ1, map_one, map_one, map_zero, map_zero]; ring

end CyclicAffine3

end FptCech


