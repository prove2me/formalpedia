-- Prove2me | Definitions.hex_96.hex_29.Def_HodgeComputerFPT_PurityThreefold_ChartBases
-- name    : HodgeComputerFPT_PurityThreefold_ChartBases
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:48:22.040583+00:00
-- url     : https://prove2.me/theorems/9629e16e-1266-5812-977d-6b91decdbcda
-- title:
--   ## Étale Data on `D(u)` and Free `Ω¹`-Basis on `D(∂₂ h)` -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityThreefold_ChartBases` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityThreefold.lean

import Definitions.hex_04.hex_64.Def_HodgeComputerFPT_PurityThreefold_CyclicBasis

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial TensorProduct

namespace FptCech

open HodgeComputer.CechDeRham

universe u

namespace CyclicAffine3

variable {K : Type u} [CommRing K] {h : Poly3 K}

lemma perm_reg_localization_away (a : CyclicAffine3 K h) (s : Poly3 K)
    {c : ℕ} (t : Fin c → Poly3 K)
    (ht : IsPermRegular (Localization.Away s) (fun i => awayMap s (t i))) :
    IsPermRegular (Localization.Away (awayMap a (ofBase s)))
      (fun i => awayMap (awayMap a (ofBase s)) (awayMap a (ofBase (t i)))) := by
  let C := CyclicAffine3 K h
  let C_s := Localization.Away (ofBase (h := h) s)
  let _ := awayBaseAlg (h := h) s
  have h1 : IsPermRegular C_s (fun i => awayMap (ofBase (h := h) s) (ofBase (t i))) := by
    have hmap := IsPermRegular.map_of_basis (basis3Away (h := h) s) ht
    have hcomp : (⇑(algebraMap (Localization.Away s) C_s) ∘ fun i => awayMap s (t i)) =
        fun i => awayMap (ofBase (h := h) s) (ofBase (t i)) := by
      funext i
      exact IsLocalization.Away.lift_eq s _ (t i)
    rwa [hcomp] at hmap
  let S₁ := Localization.Away (algebraMap C C_s a)
  let S₂ := Localization.Away (algebraMap C (Localization.Away a) (ofBase (h := h) s))
  have h12 : IsPermRegular S₁
      (algebraMap C_s S₁ ∘ fun i => awayMap (ofBase (h := h) s) (ofBase (t i))) :=
    IsPermRegular.localization (Submonoid.powers (algebraMap C C_s a)) S₁ h1
  have hloc1 : IsLocalization.Away (a * ofBase (h := h) s) S₁ :=
    IsLocalization.Away.mul (S := C_s) S₁ (ofBase (h := h) s) a
  have hloc2' : IsLocalization.Away (ofBase (h := h) s * a) S₂ :=
    IsLocalization.Away.mul (S := Localization.Away a) S₂ a (ofBase (h := h) s)
  have hloc2 : IsLocalization.Away (a * ofBase (h := h) s) S₂ := by
    rwa [mul_comm] at hloc2'
  let e : S₁ ≃ₐ[C] S₂ := IsLocalization.algEquiv (Submonoid.powers (a * ofBase (h := h) s)) S₁ S₂
  have hreg := IsPermRegular.ringEquiv e.toRingEquiv h12
  have hcomp : (⇑e.toRingEquiv ∘ algebraMap C_s S₁ ∘
      fun i => awayMap (ofBase (h := h) s) (ofBase (t i))) =
      fun i => awayMap (awayMap a (ofBase s)) (awayMap a (ofBase (t i))) := by
    funext i
    change e (algebraMap C_s S₁ (algebraMap C C_s (ofBase (t i)))) =
      algebraMap (Localization.Away a) S₂ (algebraMap C (Localization.Away a) (ofBase (t i)))
    rw [← IsScalarTower.algebraMap_apply C C_s S₁,
      ← IsScalarTower.algebraMap_apply C (Localization.Away a) S₂]
    exact e.commutes (ofBase (t i))
  rwa [hcomp] at hreg

/-- Ramified cubic cover regularity permanence: if `(t 0, …, t (c-1), h)` is permutably regular in
`Localization.Away s (Poly3 K)`, then `(ofBase (t 0), …, ofBase (t (c-1)), uGen)` is permutably
regular in `Localization.Away (awayMap a (ofBase s)) (Localization.Away a)`. -/
lemma perm_reg_u_localization_away (a : CyclicAffine3 K h) (s : Poly3 K)
    {c : ℕ} (t : Fin c → Poly3 K)
    (ht : IsPermRegular (Localization.Away s) (fun i => awayMap s (finSnoc t h i))) :
    IsPermRegular (Localization.Away (awayMap a (ofBase s)))
      (fun i => awayMap (awayMap a (ofBase s))
        (finSnoc (fun j => awayMap a (ofBase (t j))) (awayMap a uGen) i)) := by
  let C := CyclicAffine3 K h
  let C_s := Localization.Away (ofBase (h := h) s)
  let _ := awayBaseAlg (h := h) s
  have hsnoc_eq : (fun i => awayMap s (finSnoc t h i)) =
      finSnoc (fun j => awayMap s (t j)) (awayMap s h) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [finSnoc]
  rw [hsnoc_eq] at ht
  have hu3 : (awayMap (ofBase (h := h) s) uGen) ^ 3 =
      -(algebraMap (Localization.Away s) C_s (awayMap s h)) := by
    have hlift : algebraMap (Localization.Away s) C_s (awayMap s h) =
        awayMap (ofBase (h := h) s) (ofBase h) :=
      IsLocalization.Away.lift_eq s _ h
    rw [hlift, ← map_pow, uGen_cube, map_neg]
  have h1 := IsPermRegular.snoc_cube ht hu3 (basis3Away (h := h) s) (basis3Away_apply (h := h) s)
  have h1_eq : Fin.snoc (fun j => algebraMap (Localization.Away s) C_s (awayMap s (t j)))
      (awayMap (ofBase (h := h) s) uGen) =
      fun i => awayMap (ofBase (h := h) s) (finSnoc (fun j => ofBase (t j)) uGen i) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [finSnoc]
    · simp only [finSnoc, Fin.snoc_castSucc]
      exact IsLocalization.Away.lift_eq s _ (t j)
  rw [h1_eq] at h1
  let S₁ := Localization.Away (algebraMap C C_s a)
  let S₂ := Localization.Away (algebraMap C (Localization.Away a) (ofBase (h := h) s))
  have h12 : IsPermRegular S₁
      (algebraMap C_s S₁ ∘
        fun i => awayMap (ofBase (h := h) s) (finSnoc (fun j => ofBase (t j)) uGen i)) :=
    IsPermRegular.localization (Submonoid.powers (algebraMap C C_s a)) S₁ h1
  have hloc1 : IsLocalization.Away (a * ofBase (h := h) s) S₁ :=
    IsLocalization.Away.mul (S := C_s) S₁ (ofBase (h := h) s) a
  have hloc2' : IsLocalization.Away (ofBase (h := h) s * a) S₂ :=
    IsLocalization.Away.mul (S := Localization.Away a) S₂ a (ofBase (h := h) s)
  have hloc2 : IsLocalization.Away (a * ofBase (h := h) s) S₂ := by
    rwa [mul_comm] at hloc2'
  let e : S₁ ≃ₐ[C] S₂ := IsLocalization.algEquiv (Submonoid.powers (a * ofBase (h := h) s)) S₁ S₂
  have hreg := IsPermRegular.ringEquiv e.toRingEquiv h12
  have hcomp : (⇑e.toRingEquiv ∘ algebraMap C_s S₁ ∘
      fun i => awayMap (ofBase (h := h) s) (finSnoc (fun j => ofBase (t j)) uGen i)) =
      fun i => awayMap (awayMap a (ofBase s))
        (finSnoc (fun j => awayMap a (ofBase (t j))) (awayMap a uGen) i) := by
    funext i
    have hsn : finSnoc (fun j => awayMap a (ofBase (h := h) (t j))) (awayMap a uGen) i =
        awayMap a (finSnoc (fun j => ofBase (t j)) uGen i) := by
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [finSnoc]
    rw [hsn]
    change e (algebraMap C_s S₁ (algebraMap C C_s _)) =
      algebraMap (Localization.Away a) S₂ (algebraMap C (Localization.Away a) _)
    rw [← IsScalarTower.algebraMap_apply C C_s S₁,
      ← IsScalarTower.algebraMap_apply C (Localization.Away a) S₂]
    exact e.commutes _
  rwa [hcomp] at hreg

/-! ### Étale Data on `D(u)` and Free `Ω¹`-Basis on `D(∂₂ h)` -/

section ChartBases

variable {K : Type u} [Field K] [CharZero K] (h : Poly3 K)

/-- On the étale locus `R_u = Localization.Away uGen (CyclicAffine3 K h)`, `![dy₀, dy₁, dy₂]` is a
free `Ω¹`-basis and `R_u` carries `EtalePoly3Data K R_u` (feeding directly into Part 1!). -/
def etaleDataRu : EtalePoly3Data K (Localization.Away (uGen (K := K) (h := h))) := by
  let C := CyclicAffine3 K h
  let R_u := Localization.Away (uGen (K := K) (h := h))
  let ι : C →+* R_u := algebraMap C R_u
  let φ : Poly3 K →ₐ[K] R_u := (IsScalarTower.toAlgHom K C R_u).comp ofBase
  have hu_unit : IsUnit (ι uGen) := IsLocalization.Away.algebraMap_isUnit uGen
  have h3_unit : IsUnit (algebraMap K R_u (3 : K)) := by
    have h3K : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    exact h3K.map (algebraMap K R_u)
  have h3u2_unit : IsUnit ((3 : R_u) * (ι uGen) ^ 2) := by
    have h3eq : (3 : R_u) = algebraMap K R_u (3 : K) := (map_ofNat (algebraMap K R_u) 3).symm
    rw [h3eq]
    exact h3_unit.mul (hu_unit.pow 2)
  let inv3u2 : R_u := (h3u2_unit.unit⁻¹ : R_uˣ)
  have hinv3u2 : (3 : R_u) * (ι uGen) ^ 2 * inv3u2 = 1 := by
    change (h3u2_unit.unit : R_u) * (h3u2_unit.unit⁻¹ : R_uˣ) = 1
    exact Units.mul_inv _
  have hsc_u : ∀ (c : K) (q : Poly3 K), ι (ofBase (c • q)) = algebraMap K R_u c * ι (ofBase q) :=
    fun c q => by
      rw [map_smul, Algebra.smul_def, map_mul]
      exact congrArg (· * ι (ofBase q)) (IsScalarTower.algebraMap_apply K C R_u c).symm
  let Dk : Fin 3 → Derivation K C R_u := fun k =>
    mkDeriv (fun q => ι (ofBase (poly3PDeriv K k q)))
      (fun p q => by rw [map_add, map_add, map_add])
      (fun c p => by rw [poly3PDeriv_smul, hsc_u, Algebra.smul_def])
      (fun p q => by
        rw [Derivation.leibniz, map_add, map_add, smul_eq_mul, smul_eq_mul,
          map_mul, map_mul, map_mul, map_mul])
      (-(inv3u2 * ι (ofBase (poly3PDeriv K k h))))
      (by
        calc (3 : R_u) * (ι uGen) ^ 2 * -(inv3u2 * ι (ofBase (poly3PDeriv K k h)))
            = -(((3 : R_u) * (ι uGen) ^ 2 * inv3u2) * ι (ofBase (poly3PDeriv K k h))) := by ring
          _ = -(ι (ofBase (poly3PDeriv K k h))) := by rw [hinv3u2, one_mul])
  have hDk_apply : ∀ (k : Fin 3) (r : C), Dk k r =
      ι (ofBase (poly3PDeriv K k r.p0)) +
      (ι (ofBase (poly3PDeriv K k r.p1)) * ι uGen +
        ι (ofBase r.p1) * -(inv3u2 * ι (ofBase (poly3PDeriv K k h)))) +
      (ι (ofBase (poly3PDeriv K k r.p2)) * (ι uGen) ^ 2 +
        (2 : R_u) * (ι (ofBase r.p2) * ι uGen * -(inv3u2 * ι (ofBase (poly3PDeriv K k h))))) :=
    fun _ _ => rfl
  have hDk_ofBase : ∀ (k : Fin 3) (q : Poly3 K),
      Dk k (ofBase q) = ι (ofBase (poly3PDeriv K k q)) :=
    fun k q => mkDeriv_ofBase ..
  let x : Fin 3 → C := fun i => ofBase (![poly3Y0 K, poly3Y1 K, poly3Y2 K] i)
  have hDu : KaehlerDifferential.D K R_u (ι uGen) =
      ∑ k : Fin 3, (-(inv3u2 * ι (ofBase (poly3PDeriv K k h)))) •
        KaehlerDifferential.D K R_u (ι (x k)) := by
    have hcube : KaehlerDifferential.D K R_u ((ι uGen) ^ 3) =
        -(KaehlerDifferential.D K R_u (ι (ofBase h))) := by
      rw [← map_pow, uGen_cube, map_neg, map_neg]
    have hpow3 : KaehlerDifferential.D K R_u ((ι uGen) ^ 3) =
        ((3 : R_u) * (ι uGen) ^ 2) • KaehlerDifferential.D K R_u (ι uGen) := by
      rw [Derivation.leibniz_pow]
      change (3 : ℕ) • ((ι uGen) ^ 2 • KaehlerDifferential.D K R_u (ι uGen)) = _
      rw [← smul_assoc, nsmul_eq_mul, Nat.cast_ofNat]
    have hdh : KaehlerDifferential.D K R_u (ι (ofBase h)) =
        ∑ k : Fin 3, ι (ofBase (poly3PDeriv K k h)) • KaehlerDifferential.D K R_u (ι (x k)) := by
      rw [Fin.sum_univ_three]
      exact kaehlerD_poly3_pderiv φ h
    have h3eq : ((3 : R_u) * (ι uGen) ^ 2) • KaehlerDifferential.D K R_u (ι uGen) =
        -(∑ k : Fin 3, ι (ofBase (poly3PDeriv K k h)) • KaehlerDifferential.D K R_u (ι (x k))) := by
      rw [← hpow3, hcube, hdh]
    calc KaehlerDifferential.D K R_u (ι uGen)
        = (1 : R_u) • KaehlerDifferential.D K R_u (ι uGen) := (one_smul _ _).symm
      _ = (inv3u2 * ((3 : R_u) * (ι uGen) ^ 2)) • KaehlerDifferential.D K R_u (ι uGen) := by
          rw [mul_comm, hinv3u2]
      _ = inv3u2 • (((3 : R_u) * (ι uGen) ^ 2) • KaehlerDifferential.D K R_u (ι uGen)) :=
          mul_smul _ _ _
      _ = inv3u2 • -(∑ k : Fin 3, ι (ofBase (poly3PDeriv K k h)) •
            KaehlerDifferential.D K R_u (ι (x k))) := by rw [h3eq]
      _ = ∑ k : Fin 3, (-(inv3u2 * ι (ofBase (poly3PDeriv K k h)))) •
            KaehlerDifferential.D K R_u (ι (x k)) := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, neg_smul]
  have hspan : ∀ r : C, KaehlerDifferential.D K R_u (ι r) =
      ∑ k : Fin 3, Dk k r • KaehlerDifferential.D K R_u (ι (x k)) := fun r => by
    have hr : ι r = ι (ofBase r.p0) + ι (ofBase r.p1) * ι uGen + ι (ofBase r.p2) * (ι uGen) ^ 2 := by
      conv_lhs => rw [r.eq_decomp]
      simp only [map_add, map_mul, map_pow]
    have hq : ∀ q : Poly3 K, KaehlerDifferential.D K R_u (ι (ofBase q)) =
        ∑ k : Fin 3, ι (ofBase (poly3PDeriv K k q)) • KaehlerDifferential.D K R_u (ι (x k)) := fun q => by
      rw [Fin.sum_univ_three]
      exact kaehlerD_poly3_pderiv φ q
    have hDu2 : KaehlerDifferential.D K R_u ((ι uGen) ^ 2) =
        ((2 : R_u) * ι uGen) • KaehlerDifferential.D K R_u (ι uGen) := by
      rw [Derivation.leibniz_pow]
      change (2 : ℕ) • ((ι uGen) ^ 1 • KaehlerDifferential.D K R_u (ι uGen)) = _
      rw [pow_one, ← smul_assoc, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hr, map_add, map_add, Derivation.leibniz, Derivation.leibniz, hDu2, hq r.p0, hq r.p1,
      hq r.p2, hDu]
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul, ← add_smul, ← add_smul, ← add_smul]
    refine congrArg (· • KaehlerDifferential.D K R_u (ι (x k))) ?_
    rw [hDk_apply]
    ring
  have hdual : ∀ i j : Fin 3, Dk i (x j) = if i = j then 1 else 0 := fun i j => by
    change Dk i (ofBase (![poly3Y0 K, poly3Y1 K, poly3Y2 K] j)) = _
    rw [hDk_ofBase, poly3PDeriv_Y]
    split_ifs <;> simp
  have _ : Algebra.FormallyEtale C R_u := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers uGen)
  exact
    { φ := φ
      perm_reg := fun s c t ht => perm_reg_localization_away uGen s t ht
      omegaBasis := kaehlerBasisOfDerivations x Dk hspan hdual
      omegaBasis_apply := fun i => kaehlerBasisOfDerivations_apply x Dk hspan hdual i }

end ChartBases

end CyclicAffine3

end FptCech


