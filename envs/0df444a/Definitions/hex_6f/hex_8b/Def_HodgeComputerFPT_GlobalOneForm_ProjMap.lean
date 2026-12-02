-- Prove2me | Definitions.hex_6f.hex_8b.Def_HodgeComputerFPT_GlobalOneForm_ProjMap
-- name    : HodgeComputerFPT_GlobalOneForm_ProjMap
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:30:26.940146+00:00
-- url     : https://prove2.me/theorems/6f8b08e3-935a-5357-bdd4-8a8550005a08
-- title:
--   HodgeComputer definitions: GlobalOneForm ProjMap
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_ProjMap` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_cf.hex_f0.Def_HodgeComputerFPT_GlobalOneForm_GlueTwoAffineAPI
import Definitions.hex_b3.hex_8a.Def_HodgeComputerFPT_CechOmegaLift_CocycleAPI

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section ProjMapBlock6Defs

noncomputable def evalCyclic {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    (H : MvPolynomial (Fin 4) K) (z : Fin 5 → B)
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0) :
    CyclicGradRing K H →ₐ[K] B where
  toFun x :=
    MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) x.p0 +
    MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) x.p1 * z 4 +
    MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) x.p2 * z 4 ^ 2
  map_one' := by simp
  map_mul' x y := by
    simp only [CyclicGradRing.mul_p0, CyclicGradRing.mul_p1, CyclicGradRing.mul_p2,
      map_sub, map_add, map_mul]
    set zbase : Fin 4 → B := fun j => z j.castSucc
    linear_combination
      -(MvPolynomial.aeval zbase x.p1 * MvPolynomial.aeval zbase y.p2 +
        MvPolynomial.aeval zbase x.p2 * MvPolynomial.aeval zbase y.p1 +
        MvPolynomial.aeval zbase x.p2 * MvPolynomial.aeval zbase y.p2 * z 4) * hz
  map_zero' := by simp
  map_add' x y := by
    simp only [CyclicGradRing.add_p0, CyclicGradRing.add_p1, CyclicGradRing.add_p2, map_add]
    ring
  commutes' c := by
    change MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (MvPolynomial.C c) +
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) 0 * z 4 +
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) 0 * z 4 ^ 2 = algebraMap K B c
    simp

lemma evalCyclic_ofBase {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    (H : MvPolynomial (Fin 4) K) (z : Fin 5 → B)
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0)
    (p : MvPolynomial (Fin 4) K) :
    evalCyclic H z hz (CyclicGradRing.ofBase p) =
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) p := by
  simp [evalCyclic, CyclicGradRing.ofBase]

lemma evalCyclic_uGen {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    (H : MvPolynomial (Fin 4) K) (z : Fin 5 → B)
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0) :
    evalCyclic H z hz CyclicGradRing.uGen = z 4 := by
  simp [evalCyclic, CyclicGradRing.uGen]

lemma evalCyclic_Z_hom {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    (H : MvPolynomial (Fin 4) K) (z : Fin 5 → B)
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0) (s : Fin 5) :
    evalCyclic H z hz (Z_hom H s) = z s := by
  fin_cases s <;> simp [Z_hom, evalCyclic, CyclicGradRing.ofBase, CyclicGradRing.uGen]

lemma evalCyclic_G_hom_castSucc {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    (H : MvPolynomial (Fin 4) K) (z : Fin 5 → B)
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0) (k : Fin 4) :
    evalCyclic H z hz (G_hom H k.castSucc) =
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (MvPolynomial.pderiv k H) := by
  rw [G_hom_castSucc, evalCyclic_ofBase]

lemma evalCyclic_G_hom_last {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    (H : MvPolynomial (Fin 4) K) (z : Fin 5 → B)
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0) :
    evalCyclic H z hz (G_hom H 4) = 3 * z 4 ^ 2 := by
  rw [G_hom_last, map_smul, map_pow, evalCyclic_uGen]
  simp [Algebra.smul_def, map_ofNat]

lemma evalCyclic_R_hom {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    (H P4 : MvPolynomial (Fin 4) K) (z : Fin 5 → B)
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0) :
    evalCyclic H z hz (R_hom H P4) =
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) P4 * z 4 := by
  rw [R_hom, map_mul, evalCyclic_ofBase, evalCyclic_uGen]

lemma aeval_homog_scale {K B C : Type*} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (φ : B →ₐ[K] C) (z : Fin 4 → B) (z' : Fin 4 → C) (lam : C)
    (hscale : ∀ j : Fin 4, φ (z j) = lam * z' j) {d : ℕ} {p : MvPolynomial (Fin 4) K}
    (hp : p.IsHomogeneous d) :
    φ (MvPolynomial.aeval z p) = lam ^ d * MvPolynomial.aeval z' p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg : ∑ j : Fin 4, e j = d := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    simpa using h1
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_mul, φ.commutes,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_prod]
  simp_rw [map_pow, hscale, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma evalCyclic_graded_scale {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (H : MvPolynomial (Fin 4) K) (φ : B →ₐ[K] C)
    (z : Fin 5 → B) (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0)
    (z' : Fin 5 → C) (hz' : z' 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z' j.castSucc) H = 0)
    (lam : C) (hscale : ∀ s : Fin 5, φ (z s) = lam ^ wt5 s * z' s)
    {d : ℕ} {f : CyclicGradRing K H} (hf : f ∈ CyclicGradRing.grade K H d) :
    φ (evalCyclic H z hz f) = lam ^ d * evalCyclic H z' hz' f := by
  have hbase : ∀ j : Fin 4, φ (z j.castSucc) = lam * z' j.castSucc := fun j => by
    have := hscale j.castSucc
    have hw : wt5 j.castSucc = 1 := by fin_cases j <;> decide
    simpa [hw] using this
  have h4 : φ (z 4) = lam ^ 2 * z' 4 := hscale 4
  rcases hf with ⟨h0, h1, h2⟩
  dsimp only [evalCyclic, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_add, map_add, map_mul, map_mul, map_pow, h4, aeval_homog_scale φ _ _ lam hbase h0]
  have hp1 : φ (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) f.p1) * (lam ^ 2 * z' 4) =
      lam ^ d * (MvPolynomial.aeval (fun j : Fin 4 => z' j.castSucc) f.p1 * z' 4) := by
    by_cases hd2 : 2 ≤ d
    · rw [if_pos hd2] at h1
      rw [aeval_homog_scale φ _ _ lam hbase h1]
      have hexp : lam ^ (d - 2) * lam ^ 2 = lam ^ d := by rw [← pow_add, Nat.sub_add_cancel hd2]
      linear_combination (MvPolynomial.aeval (fun j : Fin 4 => z' j.castSucc) f.p1 * z' 4) * hexp
    · rw [if_neg hd2] at h1
      simp [h1]
  have hp2 : φ (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) f.p2) * (lam ^ 2 * z' 4) ^ 2 =
      lam ^ d * (MvPolynomial.aeval (fun j : Fin 4 => z' j.castSucc) f.p2 * z' 4 ^ 2) := by
    by_cases hd4 : 4 ≤ d
    · rw [if_pos hd4] at h2
      rw [aeval_homog_scale φ _ _ lam hbase h2]
      have hexp : lam ^ (d - 4) * (lam ^ 2) ^ 2 = lam ^ d := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hd4]
      linear_combination (MvPolynomial.aeval (fun j : Fin 4 => z' j.castSucc) f.p2 * z' 4 ^ 2) * hexp
    · rw [if_neg hd4] at h2
      simp [h2]
  rw [hp1, hp2]; ring

/-- Helper `RingHom` wrapper around `HomogeneousLocalization.val`. -/
noncomputable def homLocValRingHom {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedRing 𝒜] (x : Submonoid A) :
    HomogeneousLocalization 𝒜 x →+* Localization x where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

/-- Ring homomorphism `A_{(x_k)} →+* B` induced by `z : Fin 5 → B` with `z k = 1`. -/
noncomputable def awayEvalHom {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) (z : Fin 5 → B)
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0)
    (hzk : z k.castSucc = 1) :
    letI := CyclicGradRing.gradedRing hH
    HomogeneousLocalization.Away (CyclicGradRing.grade K H) (Z_hom H k.castSucc) →+* B :=
  letI := CyclicGradRing.gradedRing hH
  (IsLocalization.Away.lift (Z_hom H k.castSucc) (g := (evalCyclic H z hz).toRingHom)
    (by change IsUnit (evalCyclic H z hz (Z_hom H k.castSucc))
        rw [evalCyclic_Z_hom, hzk]; exact isUnit_one)).comp
    (homLocValRingHom (CyclicGradRing.grade K H) (Submonoid.powers (Z_hom H k.castSucc)))

lemma awayEvalHom_mk {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) (z : Fin 5 → B)
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0)
    (hzk : z k.castSucc = 1) {d : ℕ} (f : CyclicGradRing K H)
    (hf : f ∈ CyclicGradRing.grade K H d) :
    letI := CyclicGradRing.gradedRing hH
    awayEvalHom hH k z hz hzk (HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H)
      (Z_hom_mem_one H k) d f (by rw [smul_eq_mul, mul_one]; exact hf)) =
      evalCyclic H z hz f := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  dsimp only [awayEvalHom, RingHom.comp_apply, homLocValRingHom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, IsLocalization.Away.lift]
  rw [show (HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H) (Z_hom_mem_one H k) d f
        (by rw [smul_eq_mul, mul_one]; exact hf)).val =
      Localization.mk (S := Submonoid.powers (Z_hom H k.castSucc)) f
        ⟨(Z_hom H k.castSucc) ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ from rfl,
    Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  change evalCyclic H z hz f = evalCyclic H z hz (Z_hom H k.castSucc ^ d) * evalCyclic H z hz f
  rw [map_pow, evalCyclic_Z_hom, hzk, one_pow, one_mul]

lemma awayEvalHom_fromZero {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (k : Fin 4) (z : Fin 5 → B)
    (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H = 0)
    (hzk : z k.castSucc = 1) (c : K) :
    letI := CyclicGradRing.gradedRing hH
    awayEvalHom hH k z hz hzk (HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H)
      (Submonoid.powers (Z_hom H k.castSucc)) (gradZeroEquiv hH c)) = algebraMap K B c := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have h1 : HomogeneousLocalization.fromZeroRingHom (CyclicGradRing.grade K H)
      (Submonoid.powers (Z_hom H k.castSucc)) (gradZeroEquiv hH c) =
      HomogeneousLocalization.Away.mk (CyclicGradRing.grade K H) (Z_hom_mem_one H k) 0
        (CyclicGradRing.ofBase (MvPolynomial.C c)) (by
          rw [zero_smul]; exact (gradZeroEquiv hH c).2) := by
    apply HomogeneousLocalization.val_injective
    rfl
  rw [h1, awayEvalHom_mk hH k z hz hzk (CyclicGradRing.ofBase (MvPolynomial.C c)) (gradZeroEquiv hH c).2,
    evalCyclic_ofBase, MvPolynomial.aeval_C]

private lemma proj_glue_compat_abstract {R A B₀ B₁ B₀₁ : Type}
    [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B₀] [CommRing B₁] [CommRing B₀₁]
    (𝒜 : ℕ → Submodule R A) [GradedRing 𝒜]
    {f₀ f₁ : A} (hf₀ : f₀ ∈ 𝒜 1) (hf₁ : f₁ ∈ 𝒜 1)
    (inc₀ : B₀ →+* B₀₁) (inc₁ : B₁ →+* B₀₁)
    (φ₀ : HomogeneousLocalization.Away 𝒜 f₀ →+* B₀)
    (φ₁ : HomogeneousLocalization.Away 𝒜 f₁ →+* B₁)
    (φ₀₁ : HomogeneousLocalization.Away 𝒜 (f₀ * f₁) →+* B₀₁)
    (h₀ : φ₀₁.comp (HomogeneousLocalization.awayMap 𝒜 hf₁ rfl) = inc₀.comp φ₀)
    (h₁ : φ₀₁.comp (HomogeneousLocalization.awayMap 𝒜 hf₀ (mul_comm _ _)) = inc₁.comp φ₁) :
    Spec.map (CommRingCat.ofHom inc₀) ≫
        (Spec.map (CommRingCat.ofHom φ₀) ≫ Proj.awayι 𝒜 f₀ hf₀ Nat.zero_lt_one) =
      Spec.map (CommRingCat.ofHom inc₁) ≫
        (Spec.map (CommRingCat.ofHom φ₁) ≫ Proj.awayι 𝒜 f₁ hf₁ Nat.zero_lt_one) := by
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  have hL : CommRingCat.ofHom φ₀ ≫ CommRingCat.ofHom inc₀ =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hf₁ rfl) ≫ CommRingCat.ofHom φ₀₁ := by
    apply CommRingCat.hom_ext; exact h₀.symm
  have hR : CommRingCat.ofHom φ₁ ≫ CommRingCat.ofHom inc₁ =
      CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜 hf₀ (mul_comm _ _)) ≫ CommRingCat.ofHom φ₀₁ := by
    apply CommRingCat.hom_ext; exact h₁.symm
  rw [hL, hR, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

private lemma projMapFromGlue_hcomp0 {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (hu01 : IsUnit ((G.inc₀.comp (evalCyclic H z₀ hz₀)).toRingHom
      (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc))) :
    letI := CyclicGradRing.gradedRing hH
    let 𝒜 := CyclicGradRing.grade K H
    let awayEval01 : HomogeneousLocalization.Away 𝒜
        (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc) →+* G.B₀₁ :=
      (IsLocalization.Away.lift (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc)
        (g := (G.inc₀.comp (evalCyclic H z₀ hz₀)).toRingHom)
        hu01).comp (homLocValRingHom 𝒜
          (Submonoid.powers (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc)))
    awayEval01.comp (HomogeneousLocalization.awayMap 𝒜 (Z_hom_mem_one H 1) rfl) =
      G.inc₀.toRingHom.comp (awayEvalHom hH 0 z₀ hz₀ hz0_0) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  dsimp only
  apply RingHom.ext; intro x
  obtain ⟨⟨n, ⟨a, ha⟩, ⟨den, hi⟩, i, hfi⟩, rfl⟩ := HomogeneousLocalization.mk_surjective x
  dsimp only at hfi
  subst hfi
  dsimp only [awayEvalHom, RingHom.comp_apply, homLocValRingHom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, IsLocalization.Away.lift]
  rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_mk]
  have hunit0 : ∀ y : Submonoid.powers (Z_hom H (0 : Fin 4).castSucc),
      IsUnit ((evalCyclic H z₀ hz₀).toRingHom y.1) := by
    rintro ⟨_, m, rfl⟩
    change IsUnit (evalCyclic H z₀ hz₀ (Z_hom H 0 ^ m))
    rw [map_pow, evalCyclic_Z_hom, hz0_0, one_pow]
    exact isUnit_one
  have hR : IsLocalization.lift (M := Submonoid.powers (Z_hom H (0 : Fin 4).castSucc))
      (g := (evalCyclic H z₀ hz₀).toRingHom) hunit0
      (Localization.mk (S := Submonoid.powers (Z_hom H (0 : Fin 4).castSucc)) a
        ⟨(Z_hom H (0 : Fin 4).castSucc) ^ i, Submonoid.pow_mem _ (Submonoid.mem_powers _) i⟩) =
      evalCyclic H z₀ hz₀ a := by
    rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    change evalCyclic H z₀ hz₀ a = evalCyclic H z₀ hz₀ (Z_hom H 0 ^ i) * evalCyclic H z₀ hz₀ a
    rw [map_pow, evalCyclic_Z_hom, hz0_0, one_pow, one_mul]
  rw [hR, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  change G.inc₀ (evalCyclic H z₀ hz₀ (a * (Z_hom H 1) ^ i)) =
    G.inc₀ (evalCyclic H z₀ hz₀ ((Z_hom H 0 * Z_hom H 1) ^ i)) * G.inc₀ (evalCyclic H z₀ hz₀ a)
  simp only [map_mul, map_pow, evalCyclic_Z_hom, hz0_0, one_mul]
  ring

private lemma projMapFromGlue_hcomp1 {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    (hz01_1 : G.inc₀ (z₀ 1) = G.inc₀ G.s₀)
    (hu01 : IsUnit ((G.inc₀.comp (evalCyclic H z₀ hz₀)).toRingHom
      (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc))) :
    letI := CyclicGradRing.gradedRing hH
    let 𝒜 := CyclicGradRing.grade K H
    let awayEval01 : HomogeneousLocalization.Away 𝒜
        (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc) →+* G.B₀₁ :=
      (IsLocalization.Away.lift (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc)
        (g := (G.inc₀.comp (evalCyclic H z₀ hz₀)).toRingHom)
        hu01).comp (homLocValRingHom 𝒜
          (Submonoid.powers (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc)))
    awayEval01.comp (HomogeneousLocalization.awayMap 𝒜 (Z_hom_mem_one H 0) (mul_comm _ _)) =
      G.inc₁.toRingHom.comp (awayEvalHom hH 1 z₁ hz₁ hz1_1) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  dsimp only
  let 𝒜 := CyclicGradRing.grade K H
  apply RingHom.ext; intro x
  by_cases h10 : (1 : G.B₁) = 0
  · have h10' : (1 : G.B₀₁) = 0 := by
      rw [← map_one G.inc₁, h10, map_zero]
    have hall0 : ∀ y : G.B₀₁, y = 0 := fun y => by rw [← mul_one y, h10', mul_zero]
    exact (hall0 _).trans (hall0 _).symm
  obtain ⟨⟨n, ⟨a, ha⟩, ⟨den, hi⟩, i, hfi⟩, rfl⟩ := HomogeneousLocalization.mk_surjective x
  dsimp only at hfi
  subst hfi
  dsimp only [awayEvalHom, RingHom.comp_apply, homLocValRingHom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, IsLocalization.Away.lift]
  rw [HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_mk]
  have hunit1 : ∀ y : Submonoid.powers (Z_hom H (1 : Fin 4).castSucc),
      IsUnit ((evalCyclic H z₁ hz₁).toRingHom y.1) := by
    rintro ⟨_, m, rfl⟩
    change IsUnit (evalCyclic H z₁ hz₁ (Z_hom H 1 ^ m))
    rw [map_pow, evalCyclic_Z_hom, hz1_1, one_pow]
    exact isUnit_one
  have hR : IsLocalization.lift (M := Submonoid.powers (Z_hom H (1 : Fin 4).castSucc))
      (g := (evalCyclic H z₁ hz₁).toRingHom) hunit1
      (Localization.mk (S := Submonoid.powers (Z_hom H (1 : Fin 4).castSucc)) a
        ⟨(Z_hom H (1 : Fin 4).castSucc) ^ i, Submonoid.pow_mem _ (Submonoid.mem_powers _) i⟩) =
      evalCyclic H z₁ hz₁ a := by
    rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    change evalCyclic H z₁ hz₁ a = evalCyclic H z₁ hz₁ (Z_hom H 1 ^ i) * evalCyclic H z₁ hz₁ a
    rw [map_pow, evalCyclic_Z_hom, hz1_1, one_pow, one_mul]
  rw [hR, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  change G.inc₀ (evalCyclic H z₀ hz₀ (a * (Z_hom H 0) ^ i)) =
    G.inc₀ (evalCyclic H z₀ hz₀ ((Z_hom H 0 * Z_hom H 1) ^ i)) * G.inc₁ (evalCyclic H z₁ hz₁ a)
  have hdeg_eq : n = i := by
    have h1 : (Z_hom H (1 : Fin 4).castSucc) ^ i ∈ 𝒜 i := by
      simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded i (Z_hom_mem_one H 1)
    have hne : (Z_hom H (1 : Fin 4).castSucc) ^ i ≠ 0 := fun h0 => by
      have hv := congrArg (evalCyclic H z₁ hz₁) h0
      rw [map_pow, evalCyclic_Z_hom] at hv
      change z₁ 1 ^ i = evalCyclic H z₁ hz₁ 0 at hv
      rw [hz1_1, one_pow, map_zero] at hv
      exact h10 hv
    exact DirectSum.degree_eq_of_mem_mem (CyclicGradRing.grade K H) hi h1 hne
  have ha_mem : a ∈ 𝒜 i := hdeg_eq ▸ ha
  have haeval_inc1 : ∀ P : MvPolynomial (Fin 4) K,
      G.inc₁ (MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) P) =
        MvPolynomial.aeval (fun j : Fin 4 => G.inc₁ (z₁ j.castSucc)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add u v hu hv => simp [hu, hv]
    | mul_X u i hu => simp [hu]
  have hz1_01 : (G.inc₁ (z₁ 4)) ^ 3 +
      MvPolynomial.aeval (fun j : Fin 4 => G.inc₁ (z₁ j.castSucc)) H = 0 := by
    have h1 := congrArg G.inc₁ hz₁
    rw [map_add, map_pow, map_zero, haeval_inc1] at h1
    exact h1
  have hscale := evalCyclic_graded_scale H G.inc₀ z₀ hz₀ (fun s => G.inc₁ (z₁ s)) hz1_01
    (G.inc₀ G.s₀) hz01 ha_mem
  have hinc1 : evalCyclic H (fun s => G.inc₁ (z₁ s)) hz1_01 a = G.inc₁ (evalCyclic H z₁ hz₁ a) := by
    dsimp only [evalCyclic, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [map_add, map_mul, map_pow, haeval_inc1]
  rw [hinc1] at hscale
  simp only [map_mul, map_pow, evalCyclic_Z_hom, hz0_0, one_mul, one_pow, mul_one, hz01_1, hscale]

private lemma projMapFromGlue_compat {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    letI := CyclicGradRing.gradedRing hH
    G.f₀ ≫ (Spec.map (CommRingCat.ofHom (awayEvalHom hH 0 z₀ hz₀ hz0_0)) ≫
        Proj.awayι (CyclicGradRing.grade K H) (Z_hom H (0 : Fin 4).castSucc) (Z_hom_mem_one H 0) Nat.zero_lt_one) =
      G.f₁ ≫ (Spec.map (CommRingCat.ofHom (awayEvalHom hH 1 z₁ hz₁ hz1_1)) ≫
        Proj.awayι (CyclicGradRing.grade K H) (Z_hom H (1 : Fin 4).castSucc) (Z_hom_mem_one H 1) Nat.zero_lt_one) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  have hz01_1 : G.inc₀ (z₀ 1) = G.inc₀ G.s₀ := by
    have h := hz01 1
    have hw : wt5 (1 : Fin 5) = 1 := by decide
    rw [hw, pow_one, hz1_1, map_one, mul_one] at h
    exact h
  have hu01 : IsUnit ((G.inc₀.comp (evalCyclic H z₀ hz₀)).toRingHom
      (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc)) := by
    change IsUnit (G.inc₀ (evalCyclic H z₀ hz₀ (Z_hom H 0 * Z_hom H 1)))
    rw [map_mul, evalCyclic_Z_hom, evalCyclic_Z_hom, hz0_0, one_mul, hz01_1]
    exact isUnit_iff_exists_inv.mpr ⟨G.inc₁ G.s₁, G.hinv⟩
  let awayEval01 : HomogeneousLocalization.Away 𝒜
      (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc) →+* G.B₀₁ :=
    (IsLocalization.Away.lift (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc)
      (g := (G.inc₀.comp (evalCyclic H z₀ hz₀)).toRingHom)
      hu01).comp (homLocValRingHom 𝒜
        (Submonoid.powers (Z_hom H (0 : Fin 4).castSucc * Z_hom H (1 : Fin 4).castSucc)))
  have hcomp0 := projMapFromGlue_hcomp0 hH G z₀ hz₀ hz0_0 hu01
  have hcomp1 := projMapFromGlue_hcomp1 hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 hz01_1 hu01
  exact proj_glue_compat_abstract 𝒜 (Z_hom_mem_one H 0) (Z_hom_mem_one H 1)
    G.inc₀.toRingHom G.inc₁.toRingHom
    (awayEvalHom hH 0 z₀ hz₀ hz0_0) (awayEvalHom hH 1 z₁ hz₁ hz1_1) awayEval01
    hcomp0 hcomp1

/-- Glued morphism `ι : G.scheme ⟶ THScheme hH` from any 2-chart `GlueTwoAffineData K` with
weighted coordinates `(z₀, z₁)` scaling on the overlap by `inc₀ s₀`. -/
noncomputable def projMapFromGlue {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    G.scheme ⟶ THScheme hH :=
  letI : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  G.glueHom
    (Spec.map (CommRingCat.ofHom (awayEvalHom hH 0 z₀ hz₀ hz0_0)) ≫
      Proj.awayι (CyclicGradRing.grade K H) (Z_hom H (0 : Fin 4).castSucc) (Z_hom_mem_one H 0) Nat.zero_lt_one)
    (Spec.map (CommRingCat.ofHom (awayEvalHom hH 1 z₁ hz₁ hz1_1)) ≫
      Proj.awayι (CyclicGradRing.grade K H) (Z_hom H (1 : Fin 4).castSucc) (Z_hom_mem_one H 1) Nat.zero_lt_one)
    (projMapFromGlue_compat hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)

lemma ι_false_comp_projMapFromGlue {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    letI := CyclicGradRing.gradedRing hH
    G.glueData.ι false ≫ projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 =
      Spec.map (CommRingCat.ofHom (awayEvalHom hH 0 z₀ hz₀ hz0_0)) ≫
        Proj.awayι (CyclicGradRing.grade K H) (Z_hom H (0 : Fin 4).castSucc) (Z_hom_mem_one H 0) Nat.zero_lt_one := by
  unfold projMapFromGlue
  exact G.ι_false_comp_glueHom _ _ _

lemma ι_true_comp_projMapFromGlue {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    letI := CyclicGradRing.gradedRing hH
    G.glueData.ι true ≫ projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 =
      Spec.map (CommRingCat.ofHom (awayEvalHom hH 1 z₁ hz₁ hz1_1)) ≫
        Proj.awayι (CyclicGradRing.grade K H) (Z_hom H (1 : Fin 4).castSucc) (Z_hom_mem_one H 1) Nat.zero_lt_one := by
  unfold projMapFromGlue
  exact G.ι_true_comp_glueHom _ _ _

theorem projMapFromGlue_comp_sTH {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 ≫ sTH hH = G.sX := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  apply G.openCover.hom_ext
  intro b
  cases b
  · change G.glueData.ι false ≫ projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 ≫ sTH hH =
      G.glueData.ι false ≫ G.sX
    rw [← Category.assoc, ι_false_comp_projMapFromGlue, Category.assoc, sTH,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp, G.ι_false_comp_sX]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact awayEvalHom_fromZero hH 0 z₀ hz₀ hz0_0 c
  · change G.glueData.ι true ≫ projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 ≫ sTH hH =
      G.glueData.ι true ≫ G.sX
    rw [← Category.assoc, ι_true_comp_projMapFromGlue, Category.assoc, sTH,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp, G.ι_true_comp_sX]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
    exact awayEvalHom_fromZero hH 1 z₁ hz₁ hz1_1 c

lemma U0_le_preimage_projMapFromGlue_Z0 {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    letI := CyclicGradRing.gradedRing hH
    G.U₀ ≤ projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 ⁻¹ᵁ
      Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H 0) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  rintro _ ⟨y, rfl⟩
  change (G.glueData.ι false ≫ projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01).base y ∈
    Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H 0)
  rw [ι_false_comp_projMapFromGlue,
    ← Proj.opensRange_awayι (CyclicGradRing.grade K H) (Z_hom H 0) (Z_hom_mem_one H 0) Nat.zero_lt_one]
  exact ⟨(Spec.map (CommRingCat.ofHom (awayEvalHom hH 0 z₀ hz₀ hz0_0))).base y, rfl⟩

lemma U1_le_preimage_projMapFromGlue_Z1 {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    letI := CyclicGradRing.gradedRing hH
    G.U₁ ≤ projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 ⁻¹ᵁ
      Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H 1) := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  rintro _ ⟨y, rfl⟩
  change (G.glueData.ι true ≫ projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01).base y ∈
    Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H 1)
  rw [ι_true_comp_projMapFromGlue,
    ← Proj.opensRange_awayι (CyclicGradRing.grade K H) (Z_hom H 1) (Z_hom_mem_one H 1) Nat.zero_lt_one]
  exact ⟨(Spec.map (CommRingCat.ofHom (awayEvalHom hH 1 z₁ hz₁ hz1_1))).base y, rfl⟩

noncomputable def fin32Equiv : Fin 32 ≃ Bool × Fin 16 :=
  (finProdFinEquiv (m := 2) (n := 16)).symm.trans
    (Equiv.prodCongr (Equiv.ofBijective (fun i : Fin 2 => i.1 == 1) (by decide)) (Equiv.refl _))

/-- 32-open affine refinement `W32` of `ι ⁻¹ᵁ cov16` on `G.scheme`. -/
noncomputable def W32 {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    Fin 32 → G.scheme.Opens := fun r =>
  let p := fin32Equiv r
  (if p.1 then G.U₁ else G.U₀) ⊓
    (projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ p.2)

lemma W32_le_preimage_cov16 {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) (r : Fin 32) :
    W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 r ≤
      projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 ⁻¹ᵁ
        (cov16 hH h6 hSmooth).open_ (fin32Equiv r).2 :=
  inf_le_right

/-- Closed Čech 1-cocycle `c_X ∈ Z¹(W32, Ω²)` pulled back from `omegaR_cochain 2 1` along `ι`. -/
noncomputable def pulledCocycle32 {K : Type} [CommRing K]
    {H P4 : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)) :
    HodgeComputer.CechDeRham.cechObj G.sX (W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01) 2 1 :=
  FptCech.cechPullback
    (f := projMapFromGlue hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
    (sX' := G.sX) (sX := sTH hH)
    (V := W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
    (W := fun r => (cov16 hH h6 hSmooth).open_ (fin32Equiv r).2)
    (projMapFromGlue_comp_sTH hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
    (W32_le_preimage_cov16 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
    2 1 (fun α => omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2))

/-- Bundled Part 3G chart-0 `Proj`-map pullback theorem. -/
structure ProjMapPull0Bundle : Prop where
  secEquiv0_pullback_secOf : ∀ {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d),
    letI := CyclicGradRing.gradedRing hH
    G.secEquiv0 (HodgeComputer.CechDeRham.secPullback (projMapFromGlue_comp_sTH hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
      (U0_le_preimage_projMapFromGlue_Z0 hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
      (secOf hH 0 le_rfl f hf)) = evalCyclic H z₀ hz₀ f

/-- Bundled Part 3G chart-1 `Proj`-map pullback theorem. -/
structure ProjMapPull1Bundle : Prop where
  secEquiv1_pullback_secOf : ∀ {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    {d : ℕ} (f : CyclicGradRing K H) (hf : f ∈ CyclicGradRing.grade K H d),
    letI := CyclicGradRing.gradedRing hH
    G.secEquiv1 (HodgeComputer.CechDeRham.secPullback (projMapFromGlue_comp_sTH hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
      (U1_le_preimage_projMapFromGlue_Z1 hH G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01)
      (secOf hH 1 le_rfl f hf)) = evalCyclic H z₁ hz₁ f

/-- Bundled Part 3G 32-open affine-open lemma. -/
structure ProjMapAffBundle : Prop where
  W32_isAffine : ∀ {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    (r : Fin 32),
    IsAffineOpen (W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 r)

/-- Bundled Part 3G 32-open cover & cocycle theorems. -/
structure ProjMapBundle : Prop where
  W32_covers : ∀ {K : Type} [CommRing K]
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)),
    ⨆ r : Fin 32, W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01 r = ⊤
  cechDiff_pulledCocycle32 : ∀ {K : Type} [CommRing K]
    {H P4 : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6) (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (G : GlueTwoAffineData K)
    (z₀ : Fin 5 → G.B₀)
    (hz₀ : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁ : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s)),
    HodgeComputer.CechDeRham.cechDiff G.sX (W32 hH h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01) 2 1
      (pulledCocycle32 hH hP4 h6 hSmooth G z₀ hz₀ hz0_0 z₁ hz₁ hz1_1 hz01) = 0

end ProjMapBlock6Defs

end FptGlobalOneForm


