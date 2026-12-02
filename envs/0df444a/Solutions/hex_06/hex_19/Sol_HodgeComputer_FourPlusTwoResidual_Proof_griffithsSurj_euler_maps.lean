-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_maps
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:22:06.219161+00:00
-- url     : https://prove2.me/submissions/541fc888-e6b3-4651-8f77-2b3a07113403

import Definitions.hex_35.hex_8d.Def_HodgeComputerFPT_GriffithsSurj_Complex

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section EulerMapsProofs

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

omit [CharZero K] in
private lemma deriv_sq_mul_abstract {F : Type u} [CommRing F]
    (f : F → F) (hleib : ∀ a b, f (a * b) = a * f b + b * f a) (h v : F) :
    f (h ^ 2 * v) = h ^ 2 * f v + v * (2 * (h * f h)) := by
  rw [hleib, sq, hleib]
  ring

omit [CharZero K] in
private lemma twistedDiv_term_field {F : Type u} [Field F]
    (h dh v dv : F) (hh : h ≠ 0) (h3 : (3 : F) ≠ 0) :
    h ^ 2 * dv + v * (2 * (h * dh)) - 5 / (3 * h) * (h ^ 2 * v * dh) =
      h ^ 2 * (dv + (3 : F)⁻¹ * (h⁻¹ * dh) * v) := by
  field_simp [hh, h3]
  ring

omit [CharZero K] in
private lemma mem_boundaries_ofNat_succ_iff
    (F : ℕ → Type u) [∀ p, AddCommGroup (F p)] [∀ p, Module K (F p)]
    (d : ∀ p, F p →ₗ[K] F (p + 1)) (hd : ∀ p, (d (p + 1)).comp (d p) = 0)
    (p : ℕ) (x : F (p + 1)) :
    (x : (KComplex.ofNat F d hd).obj (Int.ofNat (p + 1))) ∈
      (KComplex.ofNat F d hd).boundaries (Int.ofNat (p + 1)) ↔
    ∃ y : F p, d p y = x :=
  KComplex.mem_boundaries_succ_iff (KComplex.ofNat F d hd) (Int.ofNat p) x

lemma kappaTopEquiv_mem_boundaries (α : eulerSub H hH 3)
    (hα : (α : (eulerTwistedComplex H hH).obj 3) ∈ (eulerTwistedComplex H hH).boundaries 3) :
    ((kappaTopEquiv H hH α : wtNegTwoSub H hH 4) : (twistedWtNegTwoComplex H hH).obj 4) ∈
      (twistedWtNegTwoComplex H hH).boundaries 4 := by
  obtain ⟨η, hη⟩ := (mem_boundaries_ofNat_succ_iff (K := K) _ (eulerTwistedDiff H hH)
    (eulerTwistedDiff_comp H hH) 2 α).mp hα
  let kη : wtNegTwoSub H hH 3 :=
    ⟨⟨kappaH H η.1.1.1, kappaH_mem_exteriorPower H η.1.1.2⟩,
      kappaH_mem_wtNegTwoSub H hH η.1.2⟩
  refine (mem_boundaries_ofNat_succ_iff (K := K) _ (twistedWtNegTwoDiff H hH)
    (twistedWtNegTwoDiff_comp H hH) 3 (kappaTopEquiv H hH α)).mpr ⟨-kη, ?_⟩
  refine ((twistedWtNegTwoDiff H hH 3).map_neg kη).trans ?_
  apply Subtype.ext; apply Subtype.ext
  change -(deRhamTotalDiff K (PolyLoc H) (kappaH H η.1.1.1) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * kappaH H η.1.1.1)) =
    kappaH H α.1.1.1
  rw [twistedDiff_kappaH_total H η.1.1.1, neg_neg]
  exact congrArg (fun t : eulerSub H hH 3 => kappaH H t.1.1.1) hη

lemma kappaTopEquiv_symm_mem_boundaries (γ : wtNegTwoSub H hH 4)
    (hγ : (γ : (twistedWtNegTwoComplex H hH).obj 4) ∈ (twistedWtNegTwoComplex H hH).boundaries 4) :
    (((kappaTopEquiv H hH).symm γ : eulerSub H hH 3) : (eulerTwistedComplex H hH).obj 3) ∈
      (eulerTwistedComplex H hH).boundaries 3 := by
  obtain ⟨μ, hμ⟩ := (mem_boundaries_ofNat_succ_iff (K := K) _ (twistedWtNegTwoDiff H hH)
    (twistedWtNegTwoDiff_comp H hH) 3 γ).mp hγ
  let iμ : eulerSub H hH 2 :=
    ⟨⟨⟨eulerContrH H μ.1.1, interiorContraction_mem_exteriorPower (eulerCoordH H) μ.1.2⟩,
      eulerContrH_mem_wtNegTwoSub H hH μ.2⟩,
     interiorContraction_comp_self (eulerCoordH H) μ.1.1⟩
  refine (mem_boundaries_ofNat_succ_iff (K := K) _ (eulerTwistedDiff H hH)
    (eulerTwistedDiff_comp H hH) 2 ((kappaTopEquiv H hH).symm γ)).mpr ⟨-iμ, ?_⟩
  refine ((eulerTwistedDiff H hH 2).map_neg iμ).trans ?_
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  change -((twistedDiff (isUnit_toPolyLoc_H H) 2 iμ.1.1).1) = eulerContrH H γ.1.1
  have hanti := eq_neg_of_add_eq_zero_left (eulerContrH_twistedDiff_add H hH μ.2)
  have hγeq : γ.1.1 = (twistedDiff (isUnit_toPolyLoc_H H) 3 μ.1).1 :=
    (congrArg (fun t : wtNegTwoSub H hH 4 => t.1.1) hμ).symm
  exact hanti.symm.trans (congrArg (eulerContrH H) hγeq.symm)

/-- Every element of `wtNegTwoSub H hH 4` has the form `invH^{k+1} • loc(P) • ω₄` (`P ∈ S_{6k}`),
with `k = 0` when `P = 0`. -/
lemma wtNegTwoSub_top_rep (γ : wtNegTwoSub H hH 4) :
    ∃ (k : ℕ) (P : Poly4 K), P.IsHomogeneous (6 * k) ∧
      γ.1.1 = (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (P • (omega4S (K := K)).1) := by
  obtain ⟨m, β, hβ, h1⟩ := γ.2
  cases m with
  | zero =>
    have hβ0 : β = 0 := by
      rw [polyFormWeight_eq_bot_of_lt (by omega : 6 * ((0 : ℕ) : ℤ) - 2 < 4), Submodule.mem_bot] at hβ
      exact hβ
    refine ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _, ?_⟩
    rw [h1, hβ0]; simp
  | succ k =>
    -- Every 4-form in `deRhamModule K (Poly4 K) 4` is `P • omega4S` where `P` is the unique scalar entry of `extToKoszul`!
    let x := polyDeRhamEquivKoszul (K := K) (fun _ => 0) 4 β
    let P : Poly4 K := x.2.2.2.2
    have hβ_eq : β.1 = P • (omega4S (K := K)).1 := by
      have hleft := congrArg Subtype.val ((polyDeRhamEquivKoszul (K := K) (fun _ => 0) 4).left_inv β)
      rw [← hleft]
      change koszulToExt (fun _ => 0) [0, 1, 2, 3] 4 x = P • (omega4S (K := K)).1
      simp only [koszulToExt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        zero_add, add_zero, mul_zero]
      change ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 0) *
          (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 1) *
            (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 2) *
              (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) 3) *
                algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) P))) =
        P • (omega4S (K := K)).1
      dsimp only [omega4S]
      rw [Algebra.smul_def, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Algebra.commutes P]
    have hP_hom : P.IsHomogeneous (6 * k) := by
      have hx_mem : koszulAllInHomog (K := K) (6 * ((k + 1 : ℕ) : ℤ) - 2 - (4 : ℕ))
          (allIdx4.map fun _ => (0 : Poly4 K)) 4 x := hβ
      have hP_sub : P ∈ homogSubZ K (6 * ((k + 1 : ℕ) : ℤ) - 2 - (4 : ℕ)) := hx_mem.2.2.2.2
      have hdeg_eq : (6 * ((k + 1 : ℕ) : ℤ) - 2 - (4 : ℕ)) = ((6 * k : ℕ) : ℤ) := by push_cast; ring
      rw [hdeg_eq] at hP_sub
      unfold homogSubZ at hP_sub
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hP_sub
      exact hP_sub
    exact ⟨k, P, hP_hom, by rw [h1, hβ_eq]⟩

private lemma topPoleForm_relGen_hdγS (k : ℕ) (i : Fin 4) (Q' : Poly4 K) :
    deRhamTotalDiff K (Poly4 K) (((-(pochhammer23 k : K) * (-1 : K) ^ i.1) • Q') • (dxHatS (K := K) i).1) =
      -(pochhammer23 k : K) • (MvPolynomial.pderiv i Q' • (omega4S (K := K)).1) := by
  have hsign : ∀ z : DeRhamAlg K (Poly4 K), ((-1 : K) ^ i.1) • z = (-1 : ℤ) ^ i.1 • z := fun z => by
    rw [← Int.cast_one, ← Int.cast_neg, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  rw [Algebra.smul_def, deRhamTotalDiff_mul,
      deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg (dxHatS_mem_const i), mul_zero, add_zero,
      deRhamTotalDiff_algebraMap, poly_D_eq_sum_pderiv, map_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · rw [map_smul (ExteriorAlgebra.ι (Poly4 K)), Derivation.map_smul,
        smul_assoc (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        smul_mul_assoc, smul_mul_assoc,
        smul_comm (-(pochhammer23 k : K) * (-1 : K) ^ i.1) (MvPolynomial.pderiv i Q'),
        mul_smul,
        ← mul_smul_comm ((-1 : K) ^ i.1), hsign, ι_polyBasis_mul_dxHatS i i, if_pos rfl,
        smul_comm (MvPolynomial.pderiv i Q') (-(pochhammer23 k : K))]
  · intro j _ hji
    rw [map_smul (ExteriorAlgebra.ι (Poly4 K)), Derivation.map_smul,
        smul_assoc (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        smul_mul_assoc, smul_mul_assoc,
        smul_comm (-(pochhammer23 k : K) * (-1 : K) ^ i.1) (MvPolynomial.pderiv j Q'),
        mul_smul,
        ← mul_smul_comm ((-1 : K) ^ i.1), hsign, ι_polyBasis_mul_dxHatS j i, if_neg hji,
        smul_zero, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma topPoleForm_relGen_hdHγS (k : ℕ) (i : Fin 4) (Q' : Poly4 K) :
    ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) *
        (((-(pochhammer23 k : K) * (-1 : K) ^ i.1) • Q') • (dxHatS (K := K) i).1) =
      -(pochhammer23 k : K) • ((Q' * MvPolynomial.pderiv i H) • (omega4S (K := K)).1) := by
  have hsign : ∀ z : DeRhamAlg K (Poly4 K), ((-1 : K) ^ i.1) • z = (-1 : ℤ) ^ i.1 • z := fun z => by
    rw [← Int.cast_one, ← Int.cast_neg, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  rw [poly_D_eq_sum_pderiv, map_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_assoc (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        smul_comm (MvPolynomial.pderiv i H) (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        mul_smul, smul_comm (-(pochhammer23 k : K)) ((-1 : K) ^ i.1),
        smul_comm ((-1 : K) ^ i.1) (-(pochhammer23 k : K)),
        smul_comm ((-1 : K) ^ i.1) (MvPolynomial.pderiv i H),
        smul_comm ((-1 : K) ^ i.1) Q',
        ← mul_smul_comm ((-1 : K) ^ i.1), hsign, ι_polyBasis_mul_dxHatS i i, if_pos rfl,
        smul_smul, mul_comm (MvPolynomial.pderiv i H) Q']
  · intro j _ hji
    rw [map_smul, smul_mul_assoc, mul_smul_comm, smul_assoc (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        smul_comm (MvPolynomial.pderiv j H) (-(pochhammer23 k : K) * (-1 : K) ^ i.1),
        mul_smul, smul_comm (-(pochhammer23 k : K)) ((-1 : K) ^ i.1),
        smul_comm ((-1 : K) ^ i.1) (-(pochhammer23 k : K)),
        smul_comm ((-1 : K) ^ i.1) (MvPolynomial.pderiv j H),
        smul_comm ((-1 : K) ^ i.1) Q',
        ← mul_smul_comm ((-1 : K) ^ i.1), hsign, ι_polyBasis_mul_dxHatS j i, if_neg hji,
        smul_zero, smul_zero, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma topPoleForm_relGen_hterm2 {L : Type u} [CommRing L] [Algebra K L]
    (t : L) (k : ℕ) (dh x y : DeRhamAlg K L)
    (hxy : dh * x = -(pochhammer23 k : K) • y) :
    (-((((k + 1 : ℕ) : K) • t ^ (k + 1 + 1)) • dh)) * x +
      (3 : K)⁻¹ • ((t • dh) * (t ^ (k + 1) • x)) =
      (pochhammer23 (k + 1) : K) • (t ^ (k + 2) • y) := by
  rw [neg_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ',
      show k + 1 + 1 = k + 2 by omega, hxy,
      smul_assoc ((k + 1 : ℕ) : K), smul_comm (t ^ (k + 2)) (-(pochhammer23 k : K)),
      smul_smul, smul_smul, ← neg_smul, ← add_smul]
  congr 1
  have hpoch : (pochhammer23 (k + 1) : K) =
      (pochhammer23 k : K) * ((3 * (k : K) + 2) / 3) := by
    simp only [pochhammer23_succ, Rat.cast_mul, Rat.cast_div, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast]
  rw [hpoch]
  have h3 : (3 : K) ≠ 0 := by norm_num
  push_cast; field_simp [h3]; ring

/-- **Griffiths–Dwork Pole-Reduction Identity in `C⁴`:**
`(2/3)_{k+1} • topPoleForm (k + 1) (Q * ∂_i H) - (2/3)_k • topPoleForm k (∂_i Q)` is a coboundary
in `(twistedWtNegTwoComplex H hH).boundaries 4`! -/
lemma topPoleForm_relGen_mem_boundaries (k : ℕ) (i : Fin 4) (Q : Poly4 K) :
    (pochhammer23 (k + 1) : K) • topPoleForm H hH (k + 1) (Q * MvPolynomial.pderiv i H) -
      (pochhammer23 k : K) • topPoleForm H hH k (MvPolynomial.pderiv i Q) ∈
    (twistedWtNegTwoComplex H hH).boundaries 4 := by
  let Q' : Poly4 K := homogProjZ K (6 * k + 1) Q
  have hQ'_mem : Q' ∈ homogSubZ K (6 * ((k + 1 : ℕ) : ℤ) - 2 - (3 : ℕ)) := by
    rw [show 6 * ((k + 1 : ℕ) : ℤ) - 2 - (3 : ℕ) = (6 * k + 1 : ℤ) by push_cast; ring]
    exact homogProjZ_mem (6 * k + 1) Q
  have hQ'_mul : homogProjZ K (6 * (k + 1 : ℕ)) (Q * MvPolynomial.pderiv i H) =
      Q' * MvPolynomial.pderiv i H := by
    rw [mul_comm Q, homogProjZ_mul_homogeneous (pderiv_isHomogeneous_poly hH i), mul_comm (MvPolynomial.pderiv i H)]
    dsimp only [Q']; congr 2; push_cast; ring
  have hQ'_pderiv : homogProjZ K (6 * k) (MvPolynomial.pderiv i Q) = MvPolynomial.pderiv i Q' := by
    rw [homogProjZ_pderiv]
  let γS : deRhamModule K (Poly4 K) 3 :=
    ((-(pochhammer23 k : K) * (-1 : K) ^ i.1) • Q') • dxHatS (K := K) i
  have hγS_wt : γS ∈ polyFormWeight K (6 * ((k + 1 : ℕ) : ℤ) - 2) 3 := by
    have hcoeff : (-(pochhammer23 k : K) * (-1 : K) ^ i.1) • Q' ∈
        homogSubZ K (6 * ((k + 1 : ℕ) : ℤ) - 2 - (3 : ℕ)) :=
      Submodule.smul_mem _ _ hQ'_mem
    exact smul_const_mem_polyFormWeight hcoeff (dxHatS_mem_const i) (dxHatS (K := K) i).2
  let γ : wtNegTwoSub H hH 3 :=
    ⟨⟨(invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) γS.1,
      Submodule.smul_mem _ _ (deRhamAlgMap_mem_exteriorPower (toPolyLoc H) γS.2)⟩,
     ⟨k + 1, γS, hγS_wt, rfl⟩⟩
  refine (mem_boundaries_ofNat_succ_iff (K := K) _ (twistedWtNegTwoDiff H hH)
    (twistedWtNegTwoDiff_comp H hH) 3 _).mpr ⟨γ, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  have hdγS : deRhamTotalDiff K (Poly4 K) γS.1 =
      -(pochhammer23 k : K) • (MvPolynomial.pderiv i Q' • (omega4S (K := K)).1) :=
    topPoleForm_relGen_hdγS k i Q'
  have hdHγS : ExteriorAlgebra.ι (Poly4 K) (KaehlerDifferential.D K (Poly4 K) H) * γS.1 =
      -(pochhammer23 k : K) • ((Q' * MvPolynomial.pderiv i H) • (omega4S (K := K)).1) :=
    topPoleForm_relGen_hdHγS H k i Q'
  change deRhamTotalDiff K (PolyLoc H) ((invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) γS.1) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) *
        ((invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) γS.1)) =
    (pochhammer23 (k + 1) : K) • ((invH H) ^ (k + 2) • deRhamAlgMap (toPolyLoc H)
        (homogProjZ K (6 * (k + 1 : ℕ)) (Q * MvPolynomial.pderiv i H) • (omega4S (K := K)).1)) -
      (pochhammer23 k : K) • ((invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H)
        (homogProjZ K (6 * k) (MvPolynomial.pderiv i Q) • (omega4S (K := K)).1))
  rw [hQ'_mul, hQ'_pderiv, Algebra.smul_def, deRhamTotalDiff_mul,
      AlgHom.commutes (deRhamParity K (PolyLoc H)),
      deRhamTotalDiff_invH_pow, ← deRhamAlgMap_totalDiff, hdγS, map_smul,
      ← Algebra.smul_def, smul_comm ((invH H) ^ (k + 1)) (-(pochhammer23 k : K)), neg_smul]
  have hloc_dHγ : ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) *
      deRhamAlgMap (toPolyLoc H) γS.1 =
      -(pochhammer23 k : K) • deRhamAlgMap (toPolyLoc H) ((Q' * MvPolynomial.pderiv i H) • (omega4S (K := K)).1) := by
    rw [← kaehlerMap_D (toPolyLoc H), ← deRhamAlgMap_ι, ← map_mul, hdHγS, map_smul]
  have hterm2 := topPoleForm_relGen_hterm2 (invH H) k
    (ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)))
    (deRhamAlgMap (toPolyLoc H) γS.1)
    (deRhamAlgMap (toPolyLoc H) ((Q' * MvPolynomial.pderiv i H) • (omega4S (K := K)).1)) hloc_dHγ
  rw [← Algebra.smul_def (invH H ^ (k + 1)), add_comm _ (-_ • _), add_assoc, neg_smul, hterm2, sub_eq_add_neg, add_comm]

lemma locPderiv_toPolyLoc (i : Fin 4) (P : Poly4 K) :
    locPderiv H i (toPolyLoc H P) = toPolyLoc H (MvPolynomial.pderiv i P) := by
  change (locBasis H).coord i (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H P)) = _
  rw [← kaehlerMap_D (toPolyLoc H), poly_D_eq_sum_pderiv, map_sum, map_sum,
      Finset.sum_eq_single i]
  · rw [kaehlerMap_smul, map_smul, kaehlerMap_toPolyLoc_polyBasis, Module.Basis.coord_apply,
        (locBasis H).repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [kaehlerMap_smul, map_smul, kaehlerMap_toPolyLoc_polyBasis, Module.Basis.coord_apply,
        (locBasis H).repr_self, Finsupp.single_eq_of_ne (Ne.symm hji), smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

omit [CharZero K] in
lemma locPderiv_mul (i : Fin 4) (a b : PolyLoc H) :
    locPderiv H i (a * b) = a * locPderiv H i b + b * locPderiv H i a := by
  change (locBasis H).coord i (KaehlerDifferential.D K (PolyLoc H) (a * b)) = _
  rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

lemma locPderiv_invH (i : Fin 4) :
    locPderiv H i (invH H) = -(invH H ^ 2 * toPolyLoc H (MvPolynomial.pderiv i H)) := by
  have h1 := congrArg (locPderiv H i) (toPolyLoc_H_mul_invH H)
  rw [locPderiv_mul, show locPderiv H i 1 = 0 from by
        change (locBasis H).coord i (KaehlerDifferential.D K (PolyLoc H) 1) = 0
        rw [Derivation.map_one_eq_zero, map_zero],
      locPderiv_toPolyLoc] at h1
  have h2 := congrArg (invH H * ·) h1
  rw [mul_zero, mul_add, ← mul_assoc, invH_mul_toPolyLoc_H, one_mul] at h2
  have h3 := eq_neg_of_add_eq_zero_left h2
  rw [h3, sq]; ring

lemma locToFrac_locPderiv (hH_ne : H ≠ 0) (i : Fin 4) (a : PolyLoc H) :
    locToFrac H hH_ne (locPderiv H i a) = spatialPartial K i (locToFrac H hH_ne a) := by
  obtain ⟨⟨P, ⟨_, ⟨k, rfl⟩⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers H) a
  have ha_eq : a = invH H ^ k * toPolyLoc H P := by
    have ha' : a * toPolyLoc H H ^ k = toPolyLoc H P := by
      simpa [toPolyLoc, map_pow] using ha
    calc
      a = a * (toPolyLoc H H ^ k * invH H ^ k) := by
        rw [← mul_pow, toPolyLoc_H_mul_invH, one_pow, mul_one]
      _ = (a * toPolyLoc H H ^ k) * invH H ^ k := by ring
      _ = invH H ^ k * toPolyLoc H P := by rw [ha', mul_comm]
  -- Prove by induction on `k` (using `locPderiv_mul`, `locPderiv_invH`, `locPderiv_toPolyLoc`)!
  have hinv_pow : ∀ m : ℕ,
      locToFrac H hH_ne (locPderiv H i (invH H ^ m)) =
        spatialPartial K i (locToFrac H hH_ne (invH H ^ m)) := by
    intro m; induction m with
    | zero =>
      rw [pow_zero, map_one (locToFrac H hH_ne), Derivation.map_one_eq_zero]
      change locToFrac H hH_ne ((locBasis H).coord i (KaehlerDifferential.D K (PolyLoc H) 1)) = 0
      rw [Derivation.map_one_eq_zero, map_zero, map_zero]
    | succ m' ihm =>
      rw [pow_succ, locPderiv_mul, map_add, map_mul, map_mul, ihm, map_mul,
          (spatialPartial K i).leibniz, smul_eq_mul, smul_eq_mul]
      congr 1; congr 1
      -- Show `locToFrac (locPderiv i (invH H)) = spatialPartial i (locToFrac (invH H))`:
      have hH0 : algebraMap (Poly4 K) (FractionRing (Poly4 K)) H ≠ 0 := fun h0 =>
        hH_ne (IsFractionRing.injective (Poly4 K) (FractionRing (Poly4 K)) (h0.trans (map_zero _).symm))
      rw [locPderiv_invH, locToFrac_invH, map_neg, map_mul, map_pow, locToFrac_invH,
          locToFrac_toPolyLoc, Derivation.leibniz_inv, spatialPartial_algebraMap, smul_eq_mul, sq]
      field_simp [hH0]
  rw [ha_eq, locPderiv_mul, map_add, map_mul, map_mul, locPderiv_toPolyLoc, locToFrac_toPolyLoc,
      hinv_pow k, map_mul, (spatialPartial K i).leibniz, smul_eq_mul, smul_eq_mul,
      locToFrac_toPolyLoc, spatialPartial_algebraMap]

lemma topCoeffH_omega4 :
    topCoeffH H (deRhamAlgMap (toPolyLoc H) (omega4S (K := K)).1) = 1 := by
  have hι : ∀ i : Fin 4,
      deRhamAlgMap (toPolyLoc H) (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) i)) =
        ExteriorAlgebra.ι (PolyLoc H) (locBasis H i) := fun i => by
    rw [deRhamAlgMap_ι, kaehlerMap_toPolyLoc_polyBasis]
  have hcontr : ∀ (i j : Fin 4),
      interiorContraction ((locBasis H).coord i) (ExteriorAlgebra.ι (PolyLoc H) (locBasis H j)) =
        if i = j then 1 else 0 := fun i j => by
    rw [interiorContraction_ι, Module.Basis.coord_apply, (locBasis H).repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  dsimp only [topCoeffH, omega4S]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hι,
    interiorContraction_mul, hcontr, deRhamParity_ι, map_mul,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
    ↓reduceIte, mul_zero, one_mul, add_zero, map_one]

private lemma loc_threeForm_decomp (x : DeRhamAlg K (PolyLoc H))
    (hx : x ∈ ⋀[PolyLoc H]^3 (KaehlerDifferential K (PolyLoc H))) :
    x = ∑ j : Fin 4, hatCoeffH H j x • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) := by
  have hι : ∀ a : Fin 4,
      deRhamAlgMap (toPolyLoc H) (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a)) =
        ExteriorAlgebra.ι (PolyLoc H) (locBasis H a) := fun a => by
    rw [deRhamAlgMap_ι, kaehlerMap_toPolyLoc_polyBasis]
  have hcontr : ∀ (a b : Fin 4),
      interiorContraction ((locBasis H).coord a) (ExteriorAlgebra.ι (PolyLoc H) (locBasis H b)) =
        if a = b then 1 else 0 := fun a b => by
    rw [interiorContraction_ι, Module.Basis.coord_apply, (locBasis H).repr_self]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hhat_eval : ∀ (i j : Fin 4),
      hatCoeffH H i ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) =
        if i = j then 1 else 0 := fun i j => by
    fin_cases i <;> fin_cases j <;>
      dsimp only [hatCoeffH, dxHatS] <;>
      simp only [Fin.mk.injEq, Nat.zero_ne_one, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
        Nat.reduceEqDiff, ↓reduceIte, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
        LinearMap.neg_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_neg, map_mul, hι,
        interiorContraction_mul, hcontr, deRhamParity_ι,
        show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
        show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
        show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
        show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
        zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
        neg_zero, map_zero, map_one]
  have hspan_eq : ∀ y : DeRhamAlg K (PolyLoc H),
      (∃ c : Fin 4 → PolyLoc H, y = ∑ j : Fin 4, c j • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1)) →
      y = ∑ j : Fin 4, hatCoeffH H j y • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) := by
    rintro y ⟨c, rfl⟩
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, hhat_eval j j, if_pos rfl, smul_eq_mul, mul_one]
    · intro k _ hkj; rw [map_smul, hhat_eval j k, if_neg (Ne.symm hkj), smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  apply hspan_eq
  refine exteriorPower_basis_add_induction (locBasis H) 3
    (fun t => ∃ c : Fin 4 → PolyLoc H, t = ∑ j : Fin 4, c j • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1))
    ⟨0, by simp⟩
    (fun u v ⟨cu, hu⟩ ⟨cv, hv⟩ => ⟨cu + cv, by rw [hu, hv, ← Finset.sum_add_distrib]; simp [add_smul]⟩)
    (fun a idx => ?_) hx
  have h3 : ∃ c : Fin 4 → PolyLoc H,
      ExteriorAlgebra.ιMulti (PolyLoc H) 3 (locBasis H ∘ idx) =
        ∑ j : Fin 4, c j • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) := by
    let wS : deRhamModule K (Poly4 K) 3 :=
      ⟨ExteriorAlgebra.ιMulti (Poly4 K) 3 (polyBasis (K := K) ∘ idx),
       ExteriorAlgebra.ιMulti_range _ 3 (Set.mem_range_self _)⟩
    let xK := polyDeRhamEquivKoszul (K := K) (fun _ => 0) 3 wS
    let c0 : Poly4 K := xK.1.2.2.2
    let c1 : Poly4 K := xK.2.1.2.2
    let c2 : Poly4 K := xK.2.2.1.2
    let c3 : Poly4 K := xK.2.2.2
    have hwS_eq : wS.1 =
        c0 • (dxHatS (K := K) 0).1 +
        c1 • (dxHatS (K := K) 1).1 +
        c2 • (dxHatS (K := K) 2).1 +
        c3 • (dxHatS (K := K) 3).1 := by
      have hleft := congrArg Subtype.val ((polyDeRhamEquivKoszul (K := K) (fun _ => 0) 3).left_inv wS)
      rw [← hleft]
      change koszulToExt (fun _ => 0) [0, 1, 2, 3] 3 xK = _
      have hmul_lin : ∀ (w : DeRhamAlg K (Poly4 K)) (r : Poly4 K),
          w * Algebra.linearMap (Poly4 K) (DeRhamAlg K (Poly4 K)) r = r • w := fun w r => by
        change w * algebraMap (Poly4 K) (DeRhamAlg K (Poly4 K)) r = r • w
        rw [← Algebra.commutes, ← Algebra.smul_def]
      simp only [koszulToExt, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        zero_add, add_zero, mul_zero, mul_add]
      dsimp only [dxHatS, c0, c1, c2, c3]
      simp only [← mul_assoc]
      conv_rhs => rw [add_assoc, add_assoc]
      exact congrArg₂ (· + ·) (hmul_lin _ _)
        (congrArg₂ (· + ·) (hmul_lin _ _) (congrArg₂ (· + ·) (hmul_lin _ _) (hmul_lin _ _)))
    have hloc_w : ExteriorAlgebra.ιMulti (PolyLoc H) 3 (locBasis H ∘ idx) =
        deRhamAlgMap (toPolyLoc H) wS.1 := by
      rw [deRhamAlgMap_ιMulti]; congr 1; funext k; exact (kaehlerMap_toPolyLoc_polyBasis H (idx k)).symm
    refine ⟨![toPolyLoc H c0, -toPolyLoc H c1, toPolyLoc H c2, -toPolyLoc H c3], ?_⟩
    rw [hloc_w, hwS_eq, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 by rfl,
      pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
      one_zsmul, smul_neg, neg_smul, neg_neg, map_add]
    simp only [Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap]
  obtain ⟨c, hc⟩ := h3
  exact ⟨fun j => a * c j, by rw [hc, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [mul_smul]⟩

private lemma topCoeffH_twistedDiff_three_term (j : Fin 4) (V : PolyLoc H) :
    let dz := (-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1
    topCoeffH H (deRhamTotalDiff K (PolyLoc H) (V • dz) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * (V • dz))) =
    locPderiv H j V + (3 : K)⁻¹ • (invH H * toPolyLoc H (MvPolynomial.pderiv j H)) * V := by
  dsimp only
  have hι : ∀ a : Fin 4,
      deRhamAlgMap (toPolyLoc H) (ExteriorAlgebra.ι (Poly4 K) (polyBasis (K := K) a)) =
        ExteriorAlgebra.ι (PolyLoc H) (locBasis H a) := fun a => by
    rw [deRhamAlgMap_ι, kaehlerMap_toPolyLoc_polyBasis]
  have hD_loc : ∀ (b : PolyLoc H),
      KaehlerDifferential.D K (PolyLoc H) b = ∑ i : Fin 4, locPderiv H i b • locBasis H i := fun b => by
    conv_lhs => rw [← (locBasis H).sum_repr (KaehlerDifferential.D K (PolyLoc H) b)]
    rfl
  have hdz0 : deRhamTotalDiff K (PolyLoc H) ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) = 0 := by
    rw [map_zsmul, ← deRhamAlgMap_totalDiff, deRhamTotalDiff_eq_zero_of_mem_constDeRhamAlg (dxHatS_mem_const j),
        map_zero, smul_zero]
  have hmul_dx : ∀ i : Fin 4,
      ExteriorAlgebra.ι (PolyLoc H) (locBasis H i) *
        ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1) =
      if i = j then deRhamAlgMap (toPolyLoc H) (omega4S (K := K)).1 else 0 := fun i => by
    rw [← hι i, ← map_zsmul, ← map_mul, ι_polyBasis_mul_dxHatS i j]
    split_ifs <;> simp
  have hd_part : deRhamTotalDiff K (PolyLoc H)
      (V • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1)) =
      locPderiv H j V • deRhamAlgMap (toPolyLoc H) (omega4S (K := K)).1 := by
    rw [Algebra.smul_def, deRhamTotalDiff_mul, hdz0, mul_zero, add_zero,
        deRhamTotalDiff_algebraMap, hD_loc, map_sum, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [map_smul, smul_mul_assoc, hmul_dx j, if_pos rfl]
    · intro i _ hij; rw [map_smul, smul_mul_assoc, hmul_dx i, if_neg hij, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hw_part : (invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) *
      (V • ((-1 : ℤ) ^ j.1 • deRhamAlgMap (toPolyLoc H) (dxHatS (K := K) j).1)) =
      ((invH H * toPolyLoc H (MvPolynomial.pderiv j H)) * V) •
        deRhamAlgMap (toPolyLoc H) (omega4S (K := K)).1 := by
    rw [hD_loc, map_sum, Finset.smul_sum, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [map_smul, locPderiv_toPolyLoc, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
          hmul_dx j, if_pos rfl]
    · intro i _ hij
      rw [map_smul, smul_smul, smul_mul_assoc, mul_smul_comm, hmul_dx i, if_neg hij,
          smul_zero, smul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [hd_part, hw_part, map_add, ← algebraMap_smul (PolyLoc H) (3 : K)⁻¹, map_smul, map_smul,
      map_smul, topCoeffH_omega4]
  simp only [smul_eq_mul, mul_one, smul_mul_assoc, ← Algebra.smul_def]

/-- Key Divergence Formula in `DeRhamAlg K (PolyLoc H)`:
for EVERY 3-form `η ∈ deRhamModule K (PolyLoc H) 3`,
`topCoeffH(∇_{1/3} η) = ∑ i : Fin 4, (∂_i V_i + (1/3) (H⁻¹ ∂_i H) V_i)` where `V_i = hatCoeffH i η`! -/
lemma topCoeffH_twistedDiff_three (η : deRhamModule K (PolyLoc H) 3) :
    topCoeffH H (twistedDiff (isUnit_toPolyLoc_H H) 3 η).1 =
      ∑ i : Fin 4,
        (locPderiv H i (hatCoeffH H i η.1) +
          (3 : K)⁻¹ • (invH H * toPolyLoc H (MvPolynomial.pderiv i H)) * hatCoeffH H i η.1) := by
  have hη_eq := loc_threeForm_decomp H η.1 η.2
  change topCoeffH H (deRhamTotalDiff K (PolyLoc H) η.1 +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * η.1)) = _
  conv_lhs => rw [hη_eq]
  rw [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun j _ => topCoeffH_twistedDiff_three_term H j (hatCoeffH H j η.1)

private lemma eulerH3ToRationalQuot_vanish_term (hH_ne : H ≠ 0) (i : Fin 4) (v : PolyLoc H) :
    let ιF := algebraMap (Poly4 K) (FractionRing (Poly4 K))
    spatialPartial K i ((ιF H) ^ 2 * locToFrac H hH_ne v) -
        (5 / (3 * ιF H)) * ((ιF H) ^ 2 * locToFrac H hH_ne v * ιF (MvPolynomial.pderiv i H)) =
      (ιF H) ^ 2 * locToFrac H hH_ne
        (locPderiv H i v + (3 : K)⁻¹ • (invH H * toPolyLoc H (MvPolynomial.pderiv i H)) * v) := by
  intro ιF
  have hH0 : ιF H ≠ 0 := fun h0 =>
    hH_ne (IsFractionRing.injective (Poly4 K) (FractionRing (Poly4 K)) (h0.trans (map_zero _).symm))
  have h3K : (3 : K) ≠ 0 := by norm_num
  have h3 : (3 : FractionRing (Poly4 K)) ≠ 0 := by
    rw [← map_ofNat (algebraMap K (FractionRing (Poly4 K))) 3]
    exact (map_ne_zero (algebraMap K (FractionRing (Poly4 K)))).mpr h3K
  have hsp := deriv_sq_mul_abstract (spatialPartial K i)
    (fun a b => by simp only [(spatialPartial K i).leibniz, smul_eq_mul])
    (ιF H) (locToFrac H hH_ne v)
  rw [hsp, spatialPartial_algebraMap,
      ← locToFrac_locPderiv H hH_ne i, map_add, map_mul, map_smul, map_mul,
      locToFrac_invH H hH_ne, locToFrac_toPolyLoc H hH_ne, Algebra.smul_def]
  have hcast3 : (algebraMap K (FractionRing (Poly4 K))) (3 : K)⁻¹ = (3 : FractionRing (Poly4 K))⁻¹ := by
    rw [map_inv₀, map_ofNat]
  rw [hcast3]
  dsimp only [ιF] at hH0 ⊢
  exact twistedDiv_term_field _ _ _ _ hH0 h3

lemma eulerH3ToRationalQuot_vanish_boundaries (hH_ne : H ≠ 0)
    (γ : wtNegTwoSub H hH 4)
    (hγ : (γ : (twistedWtNegTwoComplex H hH).obj 4) ∈ (twistedWtNegTwoComplex H hH).boundaries 4) :
    (algebraMap (Poly4 K) (FractionRing (Poly4 K)) H) ^ 2 * locToFrac H hH_ne (topCoeffH H γ.1.1) ∈
      twistedDivRange H := by
  obtain ⟨η, hη⟩ := (mem_boundaries_ofNat_succ_iff (K := K) _ (twistedWtNegTwoDiff H hH)
    (twistedWtNegTwoDiff_comp H hH) 3 γ).mp hγ
  have hγ_eq : γ.1 = twistedDiff (isUnit_toPolyLoc_H H) 3 η.1 :=
    (congrArg Subtype.val hη).symm
  let ιF := algebraMap (Poly4 K) (FractionRing (Poly4 K))
  let W : Fin 4 → FractionRing (Poly4 K) := fun i =>
    (ιF H) ^ 2 * locToFrac H hH_ne (hatCoeffH H i η.1.1)
  refine ⟨W, ?_⟩
  change twistedDiv H W = (ιF H) ^ 2 * locToFrac H hH_ne (topCoeffH H γ.1.1)
  rw [hγ_eq, topCoeffH_twistedDiff_three, map_sum, Finset.mul_sum]
  unfold twistedDiv
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => eulerH3ToRationalQuot_vanish_term H hH_ne i (hatCoeffH H i η.1.1)

end EulerMapsProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsEulerMapsProp.{u} where
  kappaTopEquiv_mem_boundaries := @FptGriffithsSurj.kappaTopEquiv_mem_boundaries.{u}
  kappaTopEquiv_symm_mem_boundaries := @FptGriffithsSurj.kappaTopEquiv_symm_mem_boundaries.{u}
  wtNegTwoSub_top_rep := @FptGriffithsSurj.wtNegTwoSub_top_rep.{u}
  topPoleForm_relGen_mem_boundaries := @FptGriffithsSurj.topPoleForm_relGen_mem_boundaries.{u}
  topCoeffH_omega4 := @FptGriffithsSurj.topCoeffH_omega4.{u}
  eulerH3ToRationalQuot_vanish_boundaries := @FptGriffithsSurj.eulerH3ToRationalQuot_vanish_boundaries.{u}
