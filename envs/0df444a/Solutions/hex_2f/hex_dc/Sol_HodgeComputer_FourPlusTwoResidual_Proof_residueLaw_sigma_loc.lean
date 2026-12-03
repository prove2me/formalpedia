-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_sigma_loc
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:34:07.206055+00:00
-- url     : https://prove2.me/submissions/bb964a1d-cf6b-4078-a9ce-6c6bcc47ec18

import Definitions.hex_a3.hex_d1.Def_HodgeComputerFPT_ResidueLaw_ResP3
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

section SigmaLocProofs

private def laurent3Pderiv (K : Type u) [Field K] (k : Fin 3) : Laurent3 K →ₗ[K] Laurent3 K where
  toFun f := (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) f)
  map_add' f g := by simp [map_add]
  map_smul' c f := by
    change (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) (c • f)) =
      c • (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) f)
    rw [show KaehlerDifferential.D K (Laurent3 K) (c • f) =
        c • KaehlerDifferential.D K (Laurent3 K) f from
      LinearMap.map_smul (KaehlerDifferential.D K (Laurent3 K)).toLinearMap c f]
    exact ((laurent3Basis K).coord k).map_smul_of_tower c _

private lemma laurent3Pderiv_mul (K : Type u) [Field K] (k : Fin 3) (f g : Laurent3 K) :
    laurent3Pderiv K k (f * g) = f * laurent3Pderiv K k g + g * laurent3Pderiv K k f := by
  simp only [laurent3Pderiv, LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, map_add,
    map_smul, smul_eq_mul]

private lemma laurent3Pderiv_one (K : Type u) [Field K] (k : Fin 3) :
    laurent3Pderiv K k 1 = 0 := by
  simp [laurent3Pderiv]

private lemma laurent3Pderiv_T (K : Type u) [Field K] (k j : Fin 3) :
    laurent3Pderiv K k (laurent3T K j) = if j = k then 1 else 0 := by
  change (laurent3Basis K).coord k (KaehlerDifferential.D K (Laurent3 K) (laurent3T K j)) = _
  rw [← laurent3Basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

private lemma laurent3Pderiv_TInv (K : Type u) [Field K] (k j : Fin 3) :
    laurent3Pderiv K k (laurent3TInv K j) =
      if j = k then -(laurent3TInv K k ^ 2) else 0 := by
  have h0 : laurent3Pderiv K k (laurent3T K j * laurent3TInv K j) = 0 := by
    rw [laurent3T_mul_inv, laurent3Pderiv_one]
  rw [laurent3Pderiv_mul, laurent3Pderiv_T] at h0
  have h1 := congrArg (laurent3TInv K j * ·) h0
  rw [mul_zero, mul_add, ← mul_assoc, mul_comm (laurent3TInv K j) (laurent3T K j),
      laurent3T_mul_inv, one_mul] at h1
  split_ifs at h1 ⊢ with hjk
  · subst hjk
    rw [mul_one] at h1
    rw [sq]; exact eq_neg_of_add_eq_zero_left h1
  · rw [mul_zero, mul_zero, add_zero] at h1; exact h1

variable (K : Type u) [Field K] [CharZero K]

private lemma p3Open0123EquivLaurent3_apply_basic_mk (n : ℕ) (a : MvPolynomial (Fin 4) K)
    (ha : a ∈ P3Grad K (n • 4)) :
    p3Open0123EquivLaurent3 K
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 :=
  p3Open0123EquivLaurent3_apply_mk K n a ha

omit [CharZero K] in
/-- Helper: `p3Away0123EquivLaurent3` sends every homogeneous fraction `a / (x₀ x₁ x₂ x₃)^n`
to a linear combination of monomials `t₀^{m₁ - n} t₁^{m₂ - n} t₂^{m₃ - n}` with `m₀ + m₁ + m₂ + m₃ = 4n`. -/
private lemma polyToLaurent3_dehomog_monomial (m : Fin 4 →₀ ℕ) (c : K) (n : ℕ) :
    polyToLaurent3 K (dehomogPoly K 0 (MvPolynomial.monomial m c)) *
        AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 =
      AddMonoidAlgebra.single (fun k : Fin 3 => (m ((0 : Fin 4).succAbove k) : ℤ) - (n : ℤ)) c := by
  have hdm : dehomogPoly K 0 (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun k : Fin 3 => m ((0 : Fin 4).succAbove k)) c := by
    rw [dehomogPoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succAbove _ (0 : Fin 4),
        chartVar_self, one_pow, one_mul, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp_rw [chartVar_succAbove]; rfl
  rw [hdm, polyToLaurent3_monomial, AddMonoidAlgebra.single_mul_single, mul_one]
  exact congrArg (fun e => AddMonoidAlgebra.single e c) (funext fun k => by
    change (m ((0 : Fin 4).succAbove k) : ℤ) + -(n : ℤ) = _; ring)

/-- **`σ`-Invariance of `resP3`:** `σ(x₀,x₁,x₂,x₃) = (x₀,x₁,-x₂,-x₃)` preserves `t₀⁻¹ t₁⁻¹ t₂⁻¹ dt₀∧dt₁∧dt₂`
with sign `(+1)`, hence `resP3 (σ^* x) = resP3 x`! -/
theorem resP3_sigma (x : H_dR (sP3 K) ⟨p3StdCover K⟩ 6) :
    resP3 K (H_dR_pullback (sigmaP3_comp_sP3 K) ⟨p3StdCover K⟩ ⟨p3StdCover K⟩ 6 x) = resP3 K x := by
  have hle_open : ∀ i : Fin (p3StdCover K).m,
      (p3StdCover K).open_ i ≤ sigmaP3 K ⁻¹ᵁ (p3StdCover K).open_ (id i) := fun i => by
    let j : Fin 4 := ⟨i.1, i.2⟩
    change Proj.basicOpen (P3Grad K) (MvPolynomial.X j) ≤
      sigmaP3 K ⁻¹ᵁ Proj.basicOpen (P3Grad K) (MvPolynomial.X j)
    rw [sigmaP3, Proj.map_preimage_basicOpen]
    have hX : sigmaP3Graded K (MvPolynomial.X j) = if j.1 < 2 then MvPolynomial.X j else -MvPolynomial.X j := by
      change MvPolynomial.aeval _ (MvPolynomial.X j) = _; simp
    rw [hX]; split_ifs
    · exact le_refl _
    · intro pt hpt
      change (-MvPolynomial.X j) ∉ pt.asHomogeneousIdeal
      exact fun hneg => hpt (pt.asHomogeneousIdeal.toIdeal.neg_mem_iff.mp hneg)
  rw [H_dR_pullback_eq_pullbackChainMap (sigmaP3_comp_sP3 K) ⟨p3StdCover K⟩ ⟨p3StdCover K⟩
      (p3StdCover K) (p3StdCover K) id hle_open 6]
  set e := H_dR_equiv (sP3 K) ⟨p3StdCover K⟩ (p3StdCover K) 6
  obtain ⟨⟨c, hc⟩, hc_eq⟩ := Submodule.Quotient.mk_surjective _ (e.symm x)
  have hc' : (cechDeRhamComplex (sP3 K) (p3StdCover K)).d 6 c = 0 := LinearMap.mem_ker.mp hc
  have hx : x = e ((cechDeRhamComplex (sP3 K) (p3StdCover K)).mkH 6 c hc') := by
    rw [← e.apply_symm_apply x, ← hc_eq]; rfl
  rw [hx]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [KChainMap.mapH_mkH, resP3_mkH, resP3_mkH]
  -- Pull `σ` across `p3Open0123EquivLaurent3` to `σ_L : (t₀, t₁, t₂) ↦ (t₀, -t₁, -t₂)` on `Laurent3 K`!
  let σL_add : Laurent3 K →+ Laurent3 K :=
    { toFun := fun f =>
        f.coeff.sum fun e c => AddMonoidAlgebra.single e (((-1 : K) ^ (e 1 + e 2)) * c)
      map_zero' := by simp
      map_add' := fun f g => by
        change (f + g).coeff.sum _ = f.coeff.sum _ + g.coeff.sum _
        rw [AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => by simp)
          (fun _ _ _ => by simp [mul_add, AddMonoidAlgebra.single_add]) }
  have hσL_single_add : ∀ (e : Fin 3 → ℤ) (r : K),
      σL_add (AddMonoidAlgebra.single e r) = AddMonoidAlgebra.single e (((-1 : K) ^ (e 1 + e 2)) * r) := fun e r => by
    change (AddMonoidAlgebra.single e r).coeff.sum
      (fun e' c => AddMonoidAlgebra.single e' (((-1 : K) ^ (e' 1 + e' 2)) * c)) = _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  let σL : Laurent3 K →ₐ[K] Laurent3 K :=
    { toFun := σL_add
      map_one' := by
        rw [AddMonoidAlgebra.one_def, hσL_single_add]; simp
      map_mul' := fun f g => by
        conv_lhs => rw [laurent3_as_sum f, laurent3_as_sum g, Finset.sum_mul]
        simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, map_sum, hσL_single_add]
        conv_rhs =>
          rw [laurent3_as_sum f, laurent3_as_sum g, map_sum, map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, hσL_single_add, AddMonoidAlgebra.single_mul_single]
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
        congr 1
        have hz : (-1 : K) ^ ((e₁ + e₂) 1 + (e₁ + e₂) 2) =
            (-1 : K) ^ (e₁ 1 + e₁ 2) * (-1 : K) ^ (e₂ 1 + e₂ 2) := by
          rw [← zpow_add₀ (by norm_num : (-1 : K) ≠ 0)]
          congr 1; simp only [Pi.add_apply]; ring
        rw [hz]; ring
      map_zero' := σL_add.map_zero
      map_add' := σL_add.map_add
      commutes' := fun r => by
        change σL_add (AddMonoidAlgebra.single (0 : Fin 3 → ℤ) r) = AddMonoidAlgebra.single 0 r
        rw [hσL_single_add]; simp }
  have hσL_single : ∀ (e : Fin 3 → ℤ) (r : K),
      σL (AddMonoidAlgebra.single e r) = AddMonoidAlgebra.single e (((-1 : K) ^ (e 1 + e 2)) * r) :=
    hσL_single_add
  have hfix : sigmaP3Graded K (MvPolynomial.X 0 * x123Poly K) = MvPolynomial.X 0 * x123Poly K := by
    change MvPolynomial.aeval _ (MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3)) = _
    simp only [map_mul, MvPolynomial.aeval_X,
      show (0 : Fin 4).1 < 2 by decide, show (1 : Fin 4).1 < 2 by decide,
      show ¬((2 : Fin 4).1 < 2) by decide, show ¬((3 : Fin 4).1 < 2) by decide, ↓reduceIte]
    ring
  have hle_inter : (p3StdCover K).inter (p3Id4 K) ≤
      sigmaP3 K ⁻¹ᵁ (p3StdCover K).inter (p3Id4 K) := by
    rw [p3StdCover_inter_id_eq, sigmaP3, Proj.map_preimage_basicOpen, hfix]
  have hσL_comm : (p3Open0123EquivLaurent3 K).toAlgHom.comp
      (secPullback (sigmaP3_comp_sP3 K) hle_inter) =
      σL.comp (p3Open0123EquivLaurent3 K).toAlgHom := by
    refine AlgHom.ext fun y => ?_
    obtain ⟨z, rfl⟩ := (p3Open0123EquivLaurent3 K).symm.surjective y
    -- Write `z` via `p3BasicEquiv` and `ProjSecAway.mk`:
    let w := (p3BasicEquiv K (x0123Poly_mem K) (by omega)).symm
      (secEquivOfEq (sP3 K) (p3StdCover_inter_id_eq K) ((p3Open0123EquivLaurent3 K).symm z))
    obtain ⟨n, a, ha, hw⟩ := w.mk_surjective (P3Grad K) (x0123Poly_mem K)
    have hz_eq : (p3Open0123EquivLaurent3 K).symm z =
        secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha)) := by
      have hw' : ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha = w := hw
      have h1 : secEquivOfEq (sP3 K) (p3StdCover_inter_id_eq K) ((p3Open0123EquivLaurent3 K).symm z) =
          p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha) := by
        rw [hw']; exact ((p3BasicEquiv K (x0123Poly_mem K) (by omega)).apply_symm_apply _).symm
      have h2 := congrArg (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))) h1
      simpa [secEquivOfEq, ← AlgHom.comp_apply, secRes_comp, secRes_id] using h2
    rw [hz_eq]
    have hφe : ∀ c : K, sigmaP3Graded K (p3ZeroEquiv K c).1 = (p3ZeroEquiv K c).1 := fun c => by
      change MvPolynomial.aeval _ (MvPolynomial.C c) = MvPolynomial.C c
      simp [MvPolynomial.algebraMap_eq]
    have hmap := projBasicOpenSecEquiv_map (p3ZeroEquiv K) (p3ZeroEquiv K) (sigmaP3Graded K)
      (irrelevant_le_map_of_graded_bij (sigmaP3Graded K) (sigmaP3Graded_bijective K))
      hφe
      (sigmaP3_comp_sP3 K) (x0123Poly_mem K) (by omega)
      (Proj.map_preimage_basicOpen _ _ _).ge
      (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha)
    have hcast := projBasicOpenSecEquiv_awayEquivOfEq (p3ZeroEquiv K)
      ((sigmaP3Graded K).map_mem (x0123Poly_mem K)) (x0123Poly_mem K) (by omega) hfix
      (projAwayMapGraded (p3ZeroEquiv K) (p3ZeroEquiv K) (sigmaP3Graded K) hφe (MvPolynomial.X 0 * x123Poly K)
        (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))
    have hσa : sigmaP3Poly K a ∈ P3Grad K (n • 4) := (sigmaP3Graded K).map_mem ha
    have hcast_mk : awayEquivOfEq (𝒜 := P3Grad K) hfix
        (projAwayMapGraded (p3ZeroEquiv K) (p3ZeroEquiv K) (sigmaP3Graded K) hφe (MvPolynomial.X 0 * x123Poly K)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha)) =
        ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (sigmaP3Poly K a) hσa := by
      exact away_cast_map_mk (P3Grad K) (sigmaP3Graded K) (x0123Poly_mem K) (x0123Poly_mem K) hfix a ha
    rw [hcast_mk] at hcast
    have hpull_eq : secPullback (sigmaP3_comp_sP3 K) hle_inter
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))) =
        secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (sigmaP3Poly K a) hσa)) := by
      let y1 : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K)) :=
        p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha)
      let y2 : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K)) :=
        p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (sigmaP3Poly K a) hσa)
      have hle_σ : Proj.basicOpen (P3Grad K) (sigmaP3Graded K (MvPolynomial.X 0 * x123Poly K)) ≤
          sigmaP3 K ⁻¹ᵁ Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K) :=
        (Proj.map_preimage_basicOpen _ _ _).ge
      have hmap' : secPullback (sigmaP3_comp_sP3 K) hle_σ y1 =
          secRes (sP3 K) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hfix)) y2 :=
        hmap.trans (by
          let z0 : Sec (sProj (p3ZeroEquiv K)) (Proj.basicOpen (P3Grad K) (sigmaP3Graded K (MvPolynomial.X 0 * x123Poly K))) :=
            projBasicOpenSecEquiv (p3ZeroEquiv K) ((sigmaP3Graded K).map_mem (x0123Poly_mem K)) (by omega)
              (projAwayMapGraded (p3ZeroEquiv K) (p3ZeroEquiv K) (sigmaP3Graded K) hφe (MvPolynomial.X 0 * x123Poly K)
                (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha))
          have h1 := congrArg (secRes (sProj (p3ZeroEquiv K)) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hfix))) hcast
          have hcomp : (secRes (sProj (p3ZeroEquiv K)) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hfix))).comp
              (secRes (sProj (p3ZeroEquiv K)) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hfix.symm))) =
              AlgHom.id K _ := by rw [secRes_comp, secRes_id]
          exact (congrArg (fun φ => φ z0) hcomp).symm.trans h1.symm)
      have h2 := congrArg (secRes (sP3 K) (le_of_eq ((p3StdCover_inter_id_eq K).trans
        (congrArg (Proj.basicOpen (P3Grad K)) hfix.symm)))) hmap'
      have hcomp_R : (secRes (sP3 K) (le_of_eq ((p3StdCover_inter_id_eq K).trans
          (congrArg (Proj.basicOpen (P3Grad K)) hfix.symm)))).comp
          (secRes (sP3 K) (le_of_eq (congrArg (Proj.basicOpen (P3Grad K)) hfix))) =
          secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K)) :=
        secRes_comp _ _ _
      have hcomp_L : (secPullback (sigmaP3_comp_sP3 K) hle_inter).comp
          (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))) =
          (secRes (sP3 K) (le_of_eq ((p3StdCover_inter_id_eq K).trans
            (congrArg (Proj.basicOpen (P3Grad K)) hfix.symm)))).comp
          (secPullback (sigmaP3_comp_sP3 K) hle_σ) := by
        ext u
        change ((P3 K).presheaf.map _ ≫ (sigmaP3 K).appLE _ _ _).hom u =
          ((sigmaP3 K).appLE _ _ _ ≫ (P3 K).presheaf.map _).hom u
        rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
      exact ((congrArg (fun φ => φ y1) hcomp_L).trans h2).trans (congrArg (fun φ => φ y2) hcomp_R)
    change p3Open0123EquivLaurent3 K (secPullback (sigmaP3_comp_sP3 K) hle_inter _) =
      σL (p3Open0123EquivLaurent3 K _)
    rw [hpull_eq, p3Open0123EquivLaurent3_apply_basic_mk, p3Open0123EquivLaurent3_apply_basic_mk]
    conv_lhs => rw [a.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
    conv_rhs => rw [a.as_sum, map_sum, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sigmaP3Poly_monomial, polyToLaurent3_dehomog_monomial, polyToLaurent3_dehomog_monomial,
        hσL_single]
    congr 1
    have hpow : (-1 : K) ^ (((m 2 : ℤ) - (n : ℤ)) + ((m 3 : ℤ) - (n : ℤ))) =
        (-1 : K) ^ (m 2 + m 3) := by
      have heven : ((m 2 : ℤ) - (n : ℤ)) + ((m 3 : ℤ) - (n : ℤ)) =
          ((m 2 + m 3 : ℕ) : ℤ) + (-2 * (n : ℤ)) := by push_cast; ring
      rw [heven, zpow_add₀ (by norm_num : (-1 : K) ≠ 0), zpow_natCast,
          zpow_mul, show (-1 : K) ^ (-2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
    exact congrArg (· * a.coeff m) hpow.symm
  -- Apply `hσL_comm` on 3-forms: `σL` fixes `dt₀ ∧ dt₁ ∧ dt₂` (det = `1 * (-1) * (-1) = 1`) and `(-1,-1,-1)`!
  change laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (deRhamMap (secPullback (sigmaP3_comp_sP3 K) hle_inter) 3
        (c 3 3 ⟨rfl⟩ (p3Id4 K)))) =
    laurent3Residue K (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
      (c 3 3 ⟨rfl⟩ (p3Id4 K)))
  rw [← LinearMap.comp_apply (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3),
      ← deRhamMap_comp, hσL_comm, deRhamMap_comp, LinearMap.comp_apply]
  set ω := deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
    (c 3 3 ⟨rfl⟩ (p3Id4 K))
  rw [deRhamModule_three_eq_smul_vol3 (laurent3Basis K) ω, deRhamMap_smul,
      laurent3Residue_smul_vol3]
  have hσL_vol : deRhamMap σL 3 (vol3 (laurent3Basis K)) = vol3 (laurent3Basis K) := by
    rw [deRhamModule_three_eq_smul_vol3 (laurent3Basis K) (deRhamMap σL 3 (vol3 (laurent3Basis K)))]
    have hcoe : (deRhamMap σL 3 (vol3 (laurent3Basis K))).1 =
        ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 0))) *
        ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 1))) *
        ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 2))) := by
      rw [deRhamMap_coe]; dsimp only [vol3]
      rw [map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι,
          laurent3Basis_apply, laurent3Basis_apply, laurent3Basis_apply,
          kaehlerMap_D, kaehlerMap_D, kaehlerMap_D]
    have htop : topCoord3 (laurent3Basis K) (deRhamMap σL 3 (vol3 (laurent3Basis K))) = 1 := by
      have hmem3 : ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 0))) *
          ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 1))) *
          ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (σL (laurent3T K 2))) ∈
          ⋀[Laurent3 K]^3 (KaehlerDifferential K (Laurent3 K)) := by
        rw [← hcoe]; exact (deRhamMap σL 3 _).2
      have hsub : deRhamMap σL 3 (vol3 (laurent3Basis K)) = ⟨_, hmem3⟩ := Subtype.ext hcoe
      rw [hsub, topCoord3_triple, Matrix.det_fin_three]
      have ht0 : σL (laurent3T K 0) = laurent3T K 0 := by rw [laurent3T, hσL_single]; simp
      have ht1 : σL (laurent3T K 1) = -laurent3T K 1 := by
        rw [laurent3T, hσL_single]; simp [AddMonoidAlgebra.single_neg]
      have ht2 : σL (laurent3T K 2) = -laurent3T K 2 := by
        rw [laurent3T, hσL_single]; simp [AddMonoidAlgebra.single_neg]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ht0, ht1, ht2, map_neg]
      change laurent3Pderiv K 0 (laurent3T K 0) * (-laurent3Pderiv K 1 (laurent3T K 1)) * (-laurent3Pderiv K 2 (laurent3T K 2)) -
        laurent3Pderiv K 0 (laurent3T K 0) * (-laurent3Pderiv K 2 (laurent3T K 1)) * (-laurent3Pderiv K 1 (laurent3T K 2)) -
        laurent3Pderiv K 1 (laurent3T K 0) * (-laurent3Pderiv K 0 (laurent3T K 1)) * (-laurent3Pderiv K 2 (laurent3T K 2)) +
        laurent3Pderiv K 1 (laurent3T K 0) * (-laurent3Pderiv K 2 (laurent3T K 1)) * (-laurent3Pderiv K 0 (laurent3T K 2)) +
        laurent3Pderiv K 2 (laurent3T K 0) * (-laurent3Pderiv K 0 (laurent3T K 1)) * (-laurent3Pderiv K 1 (laurent3T K 2)) -
        laurent3Pderiv K 2 (laurent3T K 0) * (-laurent3Pderiv K 1 (laurent3T K 1)) * (-laurent3Pderiv K 0 (laurent3T K 2)) = 1
      simp only [laurent3Pderiv_T, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      ring
    rw [htop, one_smul]
  rw [hσL_vol, laurent3Residue_smul_vol3]
  set f := topCoord3 (laurent3Basis K) ω
  conv_lhs => rw [laurent3_as_sum f, map_sum]
  simp_rw [hσL_single]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hmem : (fun _ : Fin 3 => (-1 : ℤ)) ∈ f.coeff.support
  · rw [Finset.sum_eq_single (fun _ : Fin 3 => (-1 : ℤ))]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      have h2 : (-1 : K) ^ ((-1 : ℤ) + (-1 : ℤ)) = 1 := by norm_num
      rw [h2, one_mul]
    · intro e _ hne; rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.single_eq_of_ne hne.symm
    · intro hnot; exact absurd hmem hnot
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun e he => by
      rw [AddMonoidAlgebra.coeff_single]
      exact Finsupp.single_eq_of_ne (by rintro rfl; exact hmem he)

lemma locAwayXiGToProjSec_comp_projSecToLocAway (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K e) :
    (locAwayXiGToProjSec K i G hG).comp (projSecToLocAway K (MvPolynomial.X i * G)) =
      AlgHom.id K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) := by
  ext z
  have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + e) := SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
  obtain ⟨n, a, ha, rfl⟩ := z.mk_surjective (P3Grad K) hXG
  let gAlg : MvPolynomial (Fin 4) K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
    ((projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom).comp
      (dehomogPoly K i)
  have hgAlg_homog : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P ∈ P3Grad K d),
      gAlg P = ProjSecAway.mk (p3ZeroEquiv K) hXG d (P * G ^ d) (by
        have h1 := SetLike.mul_mem_graded hP (SetLike.pow_mem_graded d hG)
        rwa [show d + d • e = d • (1 + e) by simp only [smul_eq_mul]; ring] at h1) := fun P hP => by
    dsimp only [gAlg]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, p3AwayEquivPoly_symm_dehomog K i P hP]
    apply HomogeneousLocalization.val_injective
    change (projAwayMapAlg (p3ZeroEquiv K) hG rfl
        (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) _ P _)).val =
      (HomogeneousLocalization.Away.mk (P3Grad K) hXG _ (P * G ^ _) _).val
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
  have hu : IsUnit (gAlg (MvPolynomial.X i * G)) := by
    rw [map_mul]
    have hXi : gAlg (MvPolynomial.X i) = 1 := by simp only [gAlg, AlgHom.comp_apply, dehomogPoly_X_self, map_one]
    have hGu : IsUnit (gAlg G) := by
      let f := (projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
      let := f.toRingHom.toAlgebra
      have := isLocalization_away_p3XiG K i G hG
      exact IsLocalization.Away.algebraMap_isUnit (S := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
        (dehomogPoly K i G)
    rw [hXi, one_mul]; exact hGu
  apply (hu.pow n).mul_right_cancel
  change locAwayXiGToProjSec K i G hG
      (HomogeneousLocalization.Away.mk (P3Grad K) hXG n a ha).val * gAlg (MvPolynomial.X i * G) ^ n =
    ProjSecAway.mk (p3ZeroEquiv K) hXG n a ha * gAlg (MvPolynomial.X i * G) ^ n
  have hlift_eq : ∀ p : MvPolynomial (Fin 4) K,
      locAwayXiGToProjSec K i G hG (algebraMap (MvPolynomial (Fin 4) K) _ p) = gAlg p := fun p =>
    IsLocalization.Away.lift_eq (MvPolynomial.X i * G) hu p
  have hcancel : (HomogeneousLocalization.Away.mk (P3Grad K) hXG n a ha).val *
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G)) ((MvPolynomial.X i * G) ^ n) =
      algebraMap (MvPolynomial (Fin 4) K) (Localization.Away (MvPolynomial.X i * G)) a := by
    rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  conv_lhs => rw [← map_pow gAlg, ← hlift_eq ((MvPolynomial.X i * G) ^ n), ← map_mul, hcancel, hlift_eq]
  rw [hgAlg_homog a ha, hgAlg_homog (MvPolynomial.X i * G) hXG]
  apply HomogeneousLocalization.val_injective
  rw [ProjSecAway.val_mul, ProjSecAway.val_pow]
  dsimp only [ProjSecAway.mk]
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    smul_eq_mul, mul_pow, ← pow_mul]
  ring

/-- `deRhamMap (projSecToLocAway K (X_i * G)) p` is split injective for every `p`! -/
lemma deRhamMap_projSecToLocAway_XiG_injective (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K)
    (hG : G ∈ P3Grad K e) (p : ℕ) :
    Function.Injective (deRhamMap (projSecToLocAway K (MvPolynomial.X i * G)) p) := by
  intro x y hxy
  have h := congrArg (deRhamMap (locAwayXiGToProjSec K i G hG) p) hxy
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp,
      locAwayXiGToProjSec_comp_projSecToLocAway, deRhamMap_id, LinearMap.id_apply,
      LinearMap.id_apply] at h
  exact h

end SigmaLocProofs

end FptResidueLaw

end

universe u

theorem solution : FptResidueLaw.ResidueLawSigmaLocProp.{u} where
  resP3_sigma := @FptResidueLaw.resP3_sigma.{u}
  deRhamMap_projSecToLocAway_XiG_injective := @FptResidueLaw.deRhamMap_projSecToLocAway_XiG_injective.{u}
