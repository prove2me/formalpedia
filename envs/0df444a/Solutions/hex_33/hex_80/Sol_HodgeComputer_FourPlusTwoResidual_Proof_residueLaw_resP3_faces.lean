-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_resP3_faces
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:25:00.574823+00:00
-- url     : https://prove2.me/submissions/1be95e49-41fd-451e-badd-378e85c40b76

import Definitions.hex_c4.hex_0a.Def_HodgeComputerFPT_ResidueLaw_ResP3Faces
import Theorems.hex_ab.hex_c6.Thm_HodgeComputer_FourPlusTwoResidual_Proof_residueLaw_resP3_a

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

section ResP3FacesProofs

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

private lemma p3Away0123EquivLaurent3_mk (n : ℕ) (a : MvPolynomial (Fin 4) K)
    (ha : a ∈ P3Grad K (n • 4)) :
    p3Away0123EquivLaurent3 K (ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n a ha) =
      polyToLaurent3 K (dehomogPoly K 0 a) * AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_resP3_a.{u}.p3Away0123EquivLaurent3_mk K n a ha

/-- Free `Fin 3`-basis of `Ω¹_{ProjSecAway (X_i · G) / K}` induced by `{d(x_{i.succAbove k} / x_i)}`! -/
def p3AwayXiGBasis (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    Module.Basis (Fin 3) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
      (KaehlerDifferential K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))) :=
  kaehlerBasisOfLoc3
    ((projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom)
    (dehomogPoly K i G) (isLocalization_away_p3XiG K i G hG)

lemma p3AwayXiGBasis_apply (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e)
    (k : Fin 3) :
    p3AwayXiGBasis K i G hG k =
      KaehlerDifferential.D K _
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) 1
          (MvPolynomial.X (i.succAbove k) * G)
          (by simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K (i.succAbove k)) hG)) := by
  rw [p3AwayXiGBasis, kaehlerBasisOfLoc3_apply]
  congr 1
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, show (MvPolynomial.X k : MvPolynomial (Fin 3) K) =
      dehomogPoly K i (MvPolynomial.X (i.succAbove k)) from (dehomogPoly_X_succAbove K i k).symm,
      p3AwayEquivPoly_symm_dehomog K i _ (mem_P3Grad_X K (i.succAbove k))]
  apply HomogeneousLocalization.val_injective
  change (projAwayMapAlg (p3ZeroEquiv K) hG rfl
      (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) 1 (MvPolynomial.X (i.succAbove k)) _)).val =
    (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) 1
      (MvPolynomial.X (i.succAbove k) * G) _).val
  rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
  simp only [pow_one]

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

/-- Helper: vanishing criterion for `laurent3Residue` on a Čech face `k : Fin 4` of `D_+(x₀x₁x₂x₃)`. -/
private lemma resP3Raw_face_vanish (k : Fin 4)
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ k.succAbove)) 3)
    (i : Fin 4) (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K 2)
    (q : MvPolynomial (Fin 4) K) (hq : q ∈ P3Grad K 1)
    (hmul_eq : MvPolynomial.X 0 * x123Poly K = MvPolynomial.X i * G * q)
    (hopen : (p3StdCover K).inter (p3Id4 K ∘ k.succAbove) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X i * G))
    (hvan : ∀ (g : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)),
      laurent3Residue K (deRhamMap ((p3Away0123EquivLaurent3 K).toAlgHom.comp
          (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq)) 3 (g • vol3 (p3AwayXiGBasis K i G hG))) = 0) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3 ω)) = 0 := by
  let eFace : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) ≃ₐ[K]
      Sec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ k.succAbove)) :=
    (p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega)).trans
      (secEquivOfEq (sP3 K) hopen.symm)
  let ω0 : deRhamModule K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) 3 :=
    deRhamMap eFace.symm.toAlgHom 3 ω
  have hω : deRhamMap eFace.toAlgHom 3 ω0 = ω := by
    have hid : eFace.toAlgHom.comp eFace.symm.toAlgHom = AlgHom.id K _ := by ext a; exact eFace.apply_symm_apply a
    have h1 := LinearMap.congr_fun (deRhamMap_comp eFace.toAlgHom eFace.symm.toAlgHom 3) ω
    exact h1.symm.trans ((LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hid) ω).trans
      (by rw [deRhamMap_id, LinearMap.id_apply]))
  have hcomp : ((p3Open0123EquivLaurent3 K).toAlgHom.comp
        (secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k))).comp
        eFace.toAlgHom =
      (p3Away0123EquivLaurent3 K).toAlgHom.comp (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq) := by
    refine AlgHom.ext fun z => ?_
    have hres := p3BasicEquiv_res K
      (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega) hq hmul_eq
      (Proj.basicOpen_mono (P3Grad K) _ _ ⟨q, hmul_eq⟩) z
    have h1 : (secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k))
        (eFace z) =
        secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq z)) := by
      let y : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X i * G)) :=
        p3BasicEquiv K (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) (by omega) z
      have hcomp1 : (secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k)).comp
            (secRes (sP3 K) (le_of_eq hopen)) =
          (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))).comp
            (secRes (sP3 K) (Proj.basicOpen_mono (P3Grad K) _ _ ⟨q, hmul_eq⟩)) := by
        rw [secRes_comp, secRes_comp]
      exact (congrArg (fun φ => φ y) hcomp1).trans
        (congrArg (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))) hres)
    change p3Open0123EquivLaurent3 K
        (secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) (eFace z)) = _
    rw [h1]
    dsimp only [p3Open0123EquivLaurent3]
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
    have hsec_cancel : secEquivOfEq (sP3 K) (p3StdCover_inter_id_eq K)
        (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))
          (p3BasicEquiv K (x0123Poly_mem K) (by omega)
            (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq z))) =
        p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq z) := by
      let y0 : Sec (sP3 K) (Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K)) :=
        p3BasicEquiv K (x0123Poly_mem K) (by omega)
          (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq z)
      have hcomp0 : (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K).symm)).comp
          (secRes (sP3 K) (le_of_eq (p3StdCover_inter_id_eq K))) = AlgHom.id K _ := by
        rw [secRes_comp, secRes_id]
      exact congrArg (fun φ => φ y0) hcomp0
    rw [hsec_cancel, AlgEquiv.symm_apply_apply]; rfl
  rw [← hω]
  have ha := LinearMap.congr_fun (deRhamMap_comp
    (secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k)) eFace.toAlgHom 3) ω0
  have hb := LinearMap.congr_fun (deRhamMap_comp (p3Open0123EquivLaurent3 K).toAlgHom
    ((secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k)).comp eFace.toAlgHom) 3) ω0
  have hstep : deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3
          (deRhamMap eFace.toAlgHom 3 ω0)) =
      deRhamMap ((p3Away0123EquivLaurent3 K).toAlgHom.comp (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq)) 3 ω0 := by
    have hc : (p3Open0123EquivLaurent3 K).toAlgHom.comp
        ((secRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k)).comp eFace.toAlgHom) =
        (p3Away0123EquivLaurent3 K).toAlgHom.comp (projAwayMapAlg (p3ZeroEquiv K) hq hmul_eq) :=
      (AlgHom.comp_assoc _ _ _).symm.trans hcomp
    exact (congrArg (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3) ha.symm).trans
      (hb.symm.trans (LinearMap.congr_fun (congrArg (fun φ => deRhamMap φ 3) hc) ω0))
  rw [hstep, deRhamModule_three_eq_smul_vol3 (p3AwayXiGBasis K i G hG) ω0]
  exact hvan (topCoord3 (p3AwayXiGBasis K i G hG) ω0)

/-- Helper: computing `laurent3Residue (deRhamMap φ 3 (g • vol3 b))` via Jacobian determinant. -/
private lemma resP3Raw_vol_map (i : Fin 4) (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K 2)
    (φ : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) →ₐ[K] Laurent3 K)
    (g : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) :
    laurent3Residue K (deRhamMap φ 3 (g • vol3 (p3AwayXiGBasis K i G hG))) =
      (φ g * Matrix.det (Matrix.of fun r c : Fin 3 =>
        laurent3Pderiv K c (φ (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) 1
          (MvPolynomial.X (i.succAbove r) * G)
          (by simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K (i.succAbove r)) hG))))).coeff
        (fun _ => -1) := by
  rw [deRhamMap_smul, laurent3Residue_apply, map_smul, smul_eq_mul]
  refine congrArg (fun x : Laurent3 K => (φ g * x).coeff (fun _ => -1)) ?_
  let gen : Fin 3 → ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) := fun r =>
    ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hG) 1
      (MvPolynomial.X (i.succAbove r) * G)
      (by simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K (i.succAbove r)) hG)
  have hcoe : (deRhamMap φ 3 (vol3 (p3AwayXiGBasis K i G hG))).1 =
      ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 0))) *
      ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 1))) *
      ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 2))) := by
    rw [deRhamMap_coe]
    dsimp only [vol3]
    rw [map_mul, map_mul, deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι,
        p3AwayXiGBasis_apply, p3AwayXiGBasis_apply, p3AwayXiGBasis_apply,
        kaehlerMap_D, kaehlerMap_D, kaehlerMap_D]
  have hmem3 : ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 0))) *
      ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 1))) *
      ExteriorAlgebra.ι (Laurent3 K) (KaehlerDifferential.D K (Laurent3 K) (φ (gen 2))) ∈
      ⋀[Laurent3 K]^3 (KaehlerDifferential K (Laurent3 K)) := by
    rw [← hcoe]; exact (deRhamMap φ 3 _).2
  have hsub : deRhamMap φ 3 (vol3 (p3AwayXiGBasis K i G hG)) = ⟨_, hmem3⟩ := Subtype.ext hcoe
  rw [hsub, topCoord3_triple]
  congr 1; ext r c
  fin_cases r <;> rfl

private lemma resP3Raw_face0
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ (0 : Fin 4).succAbove)) 3) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) 0) 3 ω)) = 0 := by
  let G0 : MvPolynomial (Fin 4) K := MvPolynomial.X 2 * MvPolynomial.X 3
  have hG0 : G0 ∈ P3Grad K 2 := SetLike.mul_mem_graded (mem_P3Grad_X K 2) (mem_P3Grad_X K 3)
  have hmul0 : MvPolynomial.X 0 * x123Poly K = MvPolynomial.X 1 * G0 * MvPolynomial.X 0 := by
    dsimp only [x123Poly, G0]; ring
  have hopen0 : (p3StdCover K).inter (p3Id4 K ∘ (0 : Fin 4).succAbove) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 1 * G0) := by
    change (⨅ r : Fin 3, Proj.basicOpen (P3Grad K) (MvPolynomial.X ((0 : Fin 4).succAbove r))) = _
    rw [fin_iInf_succ, fin_iInf_succ, iInf_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (0 : Fin 4).succAbove 0 = 1 from rfl,
      show (0 : Fin 4).succAbove 1 = 2 from rfl,
      show (0 : Fin 4).succAbove 2 = 3 from rfl,
      ← Proj.basicOpen_mul, G0]
  refine resP3Raw_face_vanish K 0 ω 1 G0 hG0 (MvPolynomial.X 0) (mem_P3Grad_X K 0) hmul0 hopen0 fun g => ?_
  let φ0 := (p3Away0123EquivLaurent3 K).toAlgHom.comp
    (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) hmul0)
  rw [resP3Raw_vol_map K 1 G0 hG0 φ0 g]
  have hφ0_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad K (n • 3)),
      φ0 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) n a ha) =
        polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X 0 ^ n)) *
          AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := fun n a ha => by
    have h1 : projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) hmul0
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) n a ha) =
        ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (a * MvPolynomial.X 0 ^ n) (by
          have h1 := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n (mem_P3Grad_X K 0))
          rwa [show n • 3 + n • 1 = n • 4 by simp only [smul_eq_mul]; ring] at h1) := by
      apply HomogeneousLocalization.val_injective
      change (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) hmul0
          (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) n a ha)).val =
        (HomogeneousLocalization.Away.mk (P3Grad K) (x0123Poly_mem K) n (a * MvPolynomial.X 0 ^ n) _).val
      rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    change p3Away0123EquivLaurent3 K (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K 0) hmul0 _) = _
    rw [h1, p3Away0123EquivLaurent3_mk]
  have hmem0 : ∀ r : Fin 3, MvPolynomial.X ((1 : Fin 4).succAbove r) * G0 ∈ P3Grad K (1 • (1 + 2)) := fun r => by
    simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K ((1 : Fin 4).succAbove r)) hG0
  have hs0 : φ0 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) 1
      (MvPolynomial.X ((1 : Fin 4).succAbove 0) * G0) (hmem0 0)) = laurent3TInv K 0 := by
    rw [hφ0_mk]
    have hmon : MvPolynomial.X ((1 : Fin 4).succAbove 0) * G0 * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![2, 0, 1, 1]) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_four, map_one, one_mul]
      change MvPolynomial.X 0 * (MvPolynomial.X 2 * MvPolynomial.X 3) * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 1
      ring
    rw [hmon, polyToLaurent3_dehomog_monomial]
    congr 1; funext j; fin_cases j <;> rfl
  have hs1 : φ0 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) 1
      (MvPolynomial.X ((1 : Fin 4).succAbove 1) * G0) (hmem0 1)) = laurent3T K 1 * laurent3TInv K 0 := by
    rw [hφ0_mk]
    have hmon : MvPolynomial.X ((1 : Fin 4).succAbove 1) * G0 * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 0, 2, 1]) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_four, map_one, one_mul]
      change MvPolynomial.X 2 * (MvPolynomial.X 2 * MvPolynomial.X 3) * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 1
      ring
    rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T, laurent3TInv, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext j; fin_cases j <;> rfl
  have hs2 : φ0 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) 1
      (MvPolynomial.X ((1 : Fin 4).succAbove 2) * G0) (hmem0 2)) = laurent3T K 2 * laurent3TInv K 0 := by
    rw [hφ0_mk]
    have hmon : MvPolynomial.X ((1 : Fin 4).succAbove 2) * G0 * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![1, 0, 1, 2]) 1 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_four, map_one, one_mul]
      change MvPolynomial.X 3 * (MvPolynomial.X 2 * MvPolynomial.X 3) * MvPolynomial.X 0 ^ 1 =
        MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1 * MvPolynomial.X 3 ^ 2
      ring
    rw [hmon, polyToLaurent3_dehomog_monomial, laurent3T, laurent3TInv, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; funext j; fin_cases j <;> rfl
  have hdet : Matrix.det (Matrix.of fun r c : Fin 3 =>
        laurent3Pderiv K c (φ0 (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) 1
          (MvPolynomial.X ((1 : Fin 4).succAbove r) * G0) (hmem0 r)))) =
      AddMonoidAlgebra.single (Pi.single 0 (-4)) (-1) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, hs0, hs1, hs2, laurent3Pderiv_mul, laurent3Pderiv_T,
      laurent3Pderiv_TInv, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul, add_zero,
      zero_add, mul_one]
    have hp4 : -(laurent3TInv K 0 ^ 2) * laurent3TInv K 0 * laurent3TInv K 0 =
        AddMonoidAlgebra.single (Pi.single 0 (-4)) (-1) := by
      rw [sq, neg_mul, neg_mul, laurent3TInv,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, ← AddMonoidAlgebra.single_neg]
      congr 1
      · funext j; fin_cases j <;> decide
      · ring
    simpa only [sub_zero, add_zero, zero_mul, mul_zero] using hp4
  rw [hdet]
  obtain ⟨n, a, ha, rfl⟩ := g.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0)
  have hg_eq : φ0 (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 1) hG0) n a ha) =
      polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X 0 ^ n)) *
        AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := hφ0_mk n a ha
  rw [hg_eq, map_mul, map_pow, dehomogPoly_X_self, one_pow, mul_one]
  conv_lhs => rw [a.as_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun m hm => ?_
  have hdeg := ha (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  rw [polyToLaurent3_dehomog_monomial, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine if_neg fun heq => ?_
  have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
  simp only [Pi.add_apply, Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero] at h0 h1 h2
  have hm1 : (m 1 : ℤ) - (n : ℤ) + (-4) = -1 := h0
  have hm2 : (m 2 : ℤ) - (n : ℤ) = -1 := h1
  have hm3 : (m 3 : ℤ) - (n : ℤ) = -1 := h2
  omega

private lemma resP3Raw_face_pos (j : Fin 3)
    (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K 2)
    (hGx : G * MvPolynomial.X j.succ = x123Poly K)
    (hopen : (p3StdCover K).inter (p3Id4 K ∘ j.succ.succAbove) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * G))
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ j.succ.succAbove)) 3) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) j.succ) 3 ω)) = 0 := by
  have hmul : MvPolynomial.X 0 * x123Poly K = MvPolynomial.X 0 * G * MvPolynomial.X j.succ := by
    rw [mul_assoc, hGx]
  refine resP3Raw_face_vanish K j.succ ω 0 G hG (MvPolynomial.X j.succ) (mem_P3Grad_X K j.succ) hmul hopen fun g => ?_
  let φ := (p3Away0123EquivLaurent3 K).toAlgHom.comp
    (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K j.succ) hmul)
  rw [resP3Raw_vol_map K 0 G hG φ g]
  have hφ_mk : ∀ (n : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad K (n • 3)),
      φ (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) n a ha) =
        polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X j.succ ^ n)) *
          AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 := fun n a ha => by
    have h1 : projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K j.succ) hmul
        (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) n a ha) =
        ProjSecAway.mk (p3ZeroEquiv K) (x0123Poly_mem K) n (a * MvPolynomial.X j.succ ^ n) (by
          have h1 := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n (mem_P3Grad_X K j.succ))
          rwa [show n • 3 + n • 1 = n • 4 by simp only [smul_eq_mul]; ring] at h1) := by
      apply HomogeneousLocalization.val_injective
      change (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K j.succ) hmul
          (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) n a ha)).val =
        (HomogeneousLocalization.Away.mk (P3Grad K) (x0123Poly_mem K) n (a * MvPolynomial.X j.succ ^ n) _).val
      rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    change p3Away0123EquivLaurent3 K (projAwayMapAlg (p3ZeroEquiv K) (mem_P3Grad_X K j.succ) hmul _) = _
    rw [h1, p3Away0123EquivLaurent3_mk]
  have hmem : ∀ r : Fin 3, MvPolynomial.X ((0 : Fin 4).succAbove r) * G ∈ P3Grad K (1 • (1 + 2)) := fun r => by
    simpa [one_smul] using SetLike.mul_mem_graded (mem_P3Grad_X K ((0 : Fin 4).succAbove r)) hG
  have hx123_L : polyToLaurent3 K (dehomogPoly K 0 (x123Poly K)) =
      AddMonoidAlgebra.single (fun _ : Fin 3 => (1 : ℤ)) 1 := by
    have hdehom : dehomogPoly K 0 (x123Poly K) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
      simp only [x123Poly, map_mul,
        show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
        show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
        show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
        dehomogPoly_X_succAbove]
    rw [hdehom, map_mul, map_mul, polyToLaurent3_X, polyToLaurent3_X, polyToLaurent3_X,
        laurent3T, laurent3T, laurent3T,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, mul_one]
    congr 1; funext c; fin_cases c <;> decide
  have hgen : ∀ r : Fin 3, φ (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) 1
      (MvPolynomial.X ((0 : Fin 4).succAbove r) * G) (hmem r)) = laurent3T K r := fun r => by
    rw [hφ_mk, pow_one, mul_assoc, hGx, map_mul, dehomogPoly_X_succAbove, map_mul,
        polyToLaurent3_X, hx123_L, mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : (fun _ : Fin 3 => (1 : ℤ)) + (fun _ : Fin 3 => -((1 : ℕ) : ℤ)) = 0 := by funext _; simp
    rw [h0, ← AddMonoidAlgebra.one_def, mul_one]
  have hdet : Matrix.det (Matrix.of fun r c : Fin 3 =>
        laurent3Pderiv K c (φ (ProjSecAway.mk (p3ZeroEquiv K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG) 1
          (MvPolynomial.X ((0 : Fin 4).succAbove r) * G) (hmem r)))) = 1 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, hgen, laurent3Pderiv_T, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    ring
  rw [hdet, mul_one]
  obtain ⟨n, a, ha, rfl⟩ := g.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K 0) hG)
  rw [show φ (HomogeneousLocalization.Away.mk _ _ n a ha) =
      polyToLaurent3 K (dehomogPoly K 0 (a * MvPolynomial.X j.succ ^ n)) *
        AddMonoidAlgebra.single (fun _ : Fin 3 => -(n : ℤ)) 1 from hφ_mk n a ha]
  rw [show a * MvPolynomial.X j.succ ^ n = ∑ m ∈ a.support,
      MvPolynomial.monomial (m + Finsupp.single j.succ n) (a.coeff m) by
    conv_lhs => rw [a.as_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]]
  rw [map_sum, map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [polyToLaurent3_dehomog_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine if_neg fun heq => ?_
  have hj := congrFun heq j
  have hsucc : (0 : Fin 4).succAbove j = j.succ := by fin_cases j <;> rfl
  simp only [hsucc, Finsupp.add_apply, Finsupp.single_eq_same] at hj
  omega

private def facePosG (j : Fin 3) : MvPolynomial (Fin 4) K :=
  match j with
  | ⟨0, _⟩ => MvPolynomial.X 2 * MvPolynomial.X 3
  | ⟨1, _⟩ => MvPolynomial.X 1 * MvPolynomial.X 3
  | ⟨2, _⟩ => MvPolynomial.X 1 * MvPolynomial.X 2

omit [CharZero K] in
private lemma facePosG_mem (j : Fin 3) : facePosG K j ∈ P3Grad K 2 := by
  fin_cases j <;> exact SetLike.mul_mem_graded (mem_P3Grad_X K _) (mem_P3Grad_X K _)

omit [CharZero K] in
private lemma facePosG_mul (j : Fin 3) : facePosG K j * MvPolynomial.X j.succ = x123Poly K := by
  fin_cases j
  · change MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 1 =
      MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3
    ring
  · change MvPolynomial.X 1 * MvPolynomial.X 3 * MvPolynomial.X 2 =
      MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3
    ring
  · change MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 =
      MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3
    ring

omit [CharZero K] in
private lemma facePosG_open (j : Fin 3) :
    (p3StdCover K).inter (p3Id4 K ∘ j.succ.succAbove) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * facePosG K j) := by
  fin_cases j
  · change (⨅ r : Fin 3, Proj.basicOpen (P3Grad K) (MvPolynomial.X ((1 : Fin 4).succAbove r))) = _
    rw [fin_iInf_succ, fin_iInf_succ, iInf_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (1 : Fin 4).succAbove 0 = 0 from rfl,
      show (1 : Fin 4).succAbove 1 = 2 from rfl,
      show (1 : Fin 4).succAbove 2 = 3 from rfl, ← Proj.basicOpen_mul, facePosG]
  · change (⨅ r : Fin 3, Proj.basicOpen (P3Grad K) (MvPolynomial.X ((2 : Fin 4).succAbove r))) = _
    rw [fin_iInf_succ, fin_iInf_succ, iInf_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).succAbove 0 = 0 from rfl,
      show (2 : Fin 4).succAbove 1 = 1 from rfl,
      show (2 : Fin 4).succAbove 2 = 3 from rfl, ← Proj.basicOpen_mul, facePosG]
  · change (⨅ r : Fin 3, Proj.basicOpen (P3Grad K) (MvPolynomial.X ((3 : Fin 4).succAbove r))) = _
    rw [fin_iInf_succ, fin_iInf_succ, iInf_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (3 : Fin 4).succAbove 0 = 0 from rfl,
      show (3 : Fin 4).succAbove 1 = 1 from rfl,
      show (3 : Fin 4).succAbove 2 = 2 from rfl, ← Proj.basicOpen_mul, facePosG]

/-- Helper: vanishing of `laurent3Residue` on all 4 Čech faces `k : Fin 4` of `(p3StdCover K).inter (p3Id4 K)`! -/
lemma resP3Raw_face_zero (k : Fin 4)
    (ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ k.succAbove)) 3) :
    laurent3Residue K
      (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
        (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3 ω)) = 0 :=
  Fin.cases (motive := fun k : Fin 4 =>
      ∀ ω : deRhamSec (sP3 K) ((p3StdCover K).inter (p3Id4 K ∘ k.succAbove)) 3,
        laurent3Residue K
          (deRhamMap (p3Open0123EquivLaurent3 K).toAlgHom 3
            (deRhamSecRes (sP3 K) (opensInter_le_face (p3StdCover K).open_ (p3Id4 K) k) 3 ω)) = 0)
    (resP3Raw_face0 K)
    (fun j ω => resP3Raw_face_pos K j (facePosG K j) (facePosG_mem K j) (facePosG_mul K j) (facePosG_open K j) ω)
    k ω

end ResP3FacesProofs

end FptResidueLaw

end

universe u

theorem solution : FptResidueLaw.ResidueLawResP3FacesProp.{u} where
  resP3Raw_face_zero := @FptResidueLaw.resP3Raw_face_zero.{u}
