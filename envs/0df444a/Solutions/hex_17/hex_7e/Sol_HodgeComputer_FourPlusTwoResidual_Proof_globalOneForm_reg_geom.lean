-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_geom
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:56:59.709149+00:00
-- url     : https://prove2.me/submissions/ca1d16cf-5a4b-41d4-98a5-c71551e68243

import Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
import Definitions.hex_03.hex_65.Def_HodgeComputerFPT_GlobalOneForm_RegBundleLift

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegGeomProof

private lemma dvr_secPullback_comp {X Y Z : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens}
    (hUV : U ≤ f ⁻¹ᵁ V) (hVW : V ≤ g ⁻¹ᵁ W) (x : HodgeComputer.CechDeRham.Sec sZ W) :
    HodgeComputer.CechDeRham.secPullback hf hUV (HodgeComputer.CechDeRham.secPullback hg hVW x) =
      HodgeComputer.CechDeRham.secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hUV.trans fun _ hx => hVW hx) x := by
  change (g.appLE W V hVW ≫ f.appLE V U hUV).hom x = ((f ≫ g).appLE W U _).hom x
  rw [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE,
    ← Category.assoc, ← Scheme.Hom.comp_app]
  rfl

private lemma dvr_cechPullback_comp {X Y Z : Scheme}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {m : ℕ} {U : Fin m → X.Opens} {V : Fin m → Y.Opens} {W : Fin m → Z.Opens}
    (hUV : ∀ r, U r ≤ f ⁻¹ᵁ V r) (hVW : ∀ r, V r ≤ g ⁻¹ᵁ W r)
    (p q : ℕ) (c : HodgeComputer.CechDeRham.cechObj sZ W p q) (α : Fin (q + 1) → Fin m) :
    FptCech.cechPullback hf hUV p q (FptCech.cechPullback hg hVW p q c) α =
      HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback (f := f ≫ g) (U := HodgeComputer.CechDeRham.opensInter W α)
        (V := HodgeComputer.CechDeRham.opensInter U α) (by rw [Category.assoc, hg, hf])
        (fun x hx => (HodgeComputer.CechDeRham.mem_opensInter W α ((f ≫ g) x)).mpr fun k =>
          hVW (α k) (hUV (α k) (HodgeComputer.CechDeRham.opensInter_le U α k hx)))) p (c α) := by
  change HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback hf _) p (HodgeComputer.CechDeRham.deRhamMap (HodgeComputer.CechDeRham.secPullback hg _) p (c α)) = _
  rw [deRhamMap_comp_app]
  exact congrArg (fun φ => HodgeComputer.CechDeRham.deRhamMap φ p (c α))
    (AlgHom.ext fun s => by rw [AlgHom.comp_apply, dvr_secPullback_comp (Y := Y)])

private lemma dvr_hz_cube_of_algHom {B M_fld : Type} [CommRing B] [CommRing M_fld]
    [Algebra K B] [Algebra K M_fld] (φ : B →ₐ[K] M_fld) (hφ : Function.Injective φ)
    (H' : MvPolynomial (Fin 4) K) (z : Fin 5 → B)
    (hz : φ (z 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => φ (z j.castSucc)) H' = 0) :
    z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H' = 0 := by
  apply hφ
  rw [map_add, map_pow, map_zero, algHom_aeval_apply]
  exact hz

private lemma evalCyclic_algHom_apply {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (H' : MvPolynomial (Fin 4) K)
    (z : Fin 5 → A) (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H' = 0)
    (hz' : φ (z 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => φ (z j.castSucc)) H' = 0)
    (f : CyclicGradRing K H') :
    φ (evalCyclic H' z hz f) = evalCyclic H' (fun s => φ (z s)) hz' f := by
  change φ (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) f.p0 +
    MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) f.p1 * z 4 +
    MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) f.p2 * z 4 ^ 2) = _
  simp only [map_add, map_mul, map_pow, algHom_aeval_apply]
  rfl

private lemma dvr_hint_z0L {D M_fld : Type} [CommRing D] [CommRing M_fld]
    [Algebra D LGamma] [Algebra D[X] M_fld] [Algebra LGamma[X] M_fld]
    (hDL : ∀ p : D[X], algebraMap LGamma[X] M_fld (Polynomial.map (algebraMap D LGamma) p) =
      algebraMap D[X] M_fld p)
    {x : M_fld} (hx : x ∈ integralClosure D[X] M_fld) :
    x ∈ integralClosure LGamma[X] M_fld := by
  let _ : Algebra D[X] LGamma[X] := (Polynomial.mapRingHom (algebraMap D LGamma)).toAlgebra
  have _ : IsScalarTower D[X] LGamma[X] M_fld := IsScalarTower.of_algebraMap_eq fun p => (hDL p).symm
  exact hx.tower_top (R := D[X])

private lemma dvr_hint_z1L {D M_fld : Type} [CommRing D] [CommRing M_fld]
    [Algebra K D] [Algebra K M_fld] [Algebra D LGamma]
    [Algebra D[T;T⁻¹] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K D[T;T⁻¹] M_fld] [IsScalarTower K LGamma[T;T⁻¹] M_fld]
    (hDL_inf : ∀ p : D[X], invPolyToM K LGamma M_fld (Polynomial.map (algebraMap D LGamma) p) =
      invPolyToM K D M_fld p)
    {x : M_fld} (hx : x ∈ P1InfSubalg K D M_fld) :
    x ∈ P1InfSubalg K LGamma M_fld := by
  let _ : Algebra D[X] LGamma[X] := (Polynomial.mapRingHom (algebraMap D LGamma)).toAlgebra
  let _ : Algebra D[X] M_fld := (invPolyToM K D M_fld).toRingHom.toAlgebra
  let _ : Algebra LGamma[X] M_fld := (invPolyToM K LGamma M_fld).toRingHom.toAlgebra
  have _ : IsScalarTower D[X] LGamma[X] M_fld := IsScalarTower.of_algebraMap_eq fun p => (hDL_inf p).symm
  exact hx.tower_top (R := D[X])

private lemma dvr_hpull0_val {M_fld : Type} [CommRing M_fld] [Algebra K M_fld]
    {H' : MvPolynomial (Fin 4) K} (hH'_hom : H'.IsHomogeneous 6)
    (G : GlueTwoAffineData K) {X' : Scheme} (j : X' ⟶ G.scheme)
    {B0L : Type} {_ : Semiring B0L} {_ : Algebra K B0L}
    (e0L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀) ≃ₐ[K] B0L)
    (valL : B0L → M_fld) (φ₀ : G.B₀ →ₐ[K] M_fld)
    (hpb0 : ∀ x, valL (e0L (HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ G.sX) (sY := G.sX) rfl (le_refl _) x)) =
      φ₀ (G.secEquiv0 x))
    (z₀ : Fin 5 → G.B₀)
    (hz₀_cube : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H' = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁_cube : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H' = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    (hz0M_cube : φ₀ (z₀ 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => φ₀ (z₀ j.castSucc)) H' = 0)
    {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d) :
    let ι := projMapFromGlue hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01
    let hιs := projMapFromGlue_comp_sTH hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01
    let hjιs : (j ≫ ι) ≫ sTH hH'_hom = j ≫ G.sX := by rw [Category.assoc, hιs]
    let hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
        j ⁻¹ᵁ G.U₀ ≤ (j ≫ ι) ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0) :=
      fun _ hx => U0_le_preimage_projMapFromGlue_Z0 hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 hx
    valL (e0L (HodgeComputer.CechDeRham.secPullback hjιs hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf))) =
      evalCyclic H' (fun s => φ₀ (z₀ s)) hz0M_cube f := by
  intro ι hιs hjιs hU0L_Z0
  have hcomp : HodgeComputer.CechDeRham.secPullback hjιs hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf) =
      HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ G.sX) (sY := G.sX) rfl (le_refl _)
        (HodgeComputer.CechDeRham.secPullback hιs
          (U0_le_preimage_projMapFromGlue_Z0 hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01)
          (secOf hH'_hom 0 le_rfl f hf)) := by
    rw [← dvr_secPullback_comp]
  rw [hcomp, hpb0,
    secEquiv0_pullback_secOf hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 f hf]
  exact evalCyclic_algHom_apply φ₀ H' z₀ hz₀_cube hz0M_cube f

private lemma dvr_hpull1_val {M_fld : Type} [CommRing M_fld] [Algebra K M_fld]
    {H' : MvPolynomial (Fin 4) K} (hH'_hom : H'.IsHomogeneous 6)
    (G : GlueTwoAffineData K) {X' : Scheme} (j : X' ⟶ G.scheme)
    {B1L : Type} {_ : Semiring B1L} {_ : Algebra K B1L}
    (e1L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₁) ≃ₐ[K] B1L)
    (valL : B1L → M_fld) (φ₁ : G.B₁ →ₐ[K] M_fld)
    (hpb1 : ∀ x, valL (e1L (HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ G.sX) (sY := G.sX) rfl (le_refl _) x)) =
      φ₁ (G.secEquiv1 x))
    (z₀ : Fin 5 → G.B₀)
    (hz₀_cube : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H' = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁_cube : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H' = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    (hz1M_cube : φ₁ (z₁ 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => φ₁ (z₁ j.castSucc)) H' = 0)
    {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d) :
    let ι := projMapFromGlue hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01
    let hιs := projMapFromGlue_comp_sTH hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01
    let hjιs : (j ≫ ι) ≫ sTH hH'_hom = j ≫ G.sX := by rw [Category.assoc, hιs]
    let hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
        j ⁻¹ᵁ G.U₁ ≤ (j ≫ ι) ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1) :=
      fun _ hx => U1_le_preimage_projMapFromGlue_Z1 hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 hx
    valL (e1L (HodgeComputer.CechDeRham.secPullback hjιs hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf))) =
      evalCyclic H' (fun s => φ₁ (z₁ s)) hz1M_cube f := by
  intro ι hιs hjιs hU1L_Z1
  have hcomp : HodgeComputer.CechDeRham.secPullback hjιs hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf) =
      HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ G.sX) (sY := G.sX) rfl (le_refl _)
        (HodgeComputer.CechDeRham.secPullback hιs
          (U1_le_preimage_projMapFromGlue_Z1 hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01)
          (secOf hH'_hom 1 le_rfl f hf)) := by
    rw [← dvr_secPullback_comp]
  rw [hcomp, hpb1,
    secEquiv1_pullback_secOf hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 f hf]
  exact evalCyclic_algHom_apply φ₁ H' z₁ hz₁_cube hz1M_cube f

private lemma dvr_hcL {H' P4' : MvPolynomial (Fin 4) K}
    (hH'_hom : H'.IsHomogeneous 6) (hP4'_hom : P4'.IsHomogeneous 4)
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    (G : GlueTwoAffineData K) {X' : Scheme} (j : X' ⟶ G.scheme)
    (z₀ : Fin 5 → G.B₀)
    (hz₀_cube : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H' = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁_cube : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H' = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    (α : Fin 2 → Fin 32) :
    let ι := projMapFromGlue hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01
    let W := W32 hH'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01
    let cX := pulledCocycle32 hH'_hom hP4'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01
    let hιs := projMapFromGlue_comp_sTH hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01
    let hWL_cov : ∀ r : Fin 32, j ⁻¹ᵁ W r ≤ (j ≫ ι) ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2 :=
      fun r _ hx => W32_le_preimage_cov16 hH'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 r hx
    FptCech.cechPullback (f := j) (sX' := j ≫ G.sX) (sX := G.sX) (V := fun r => j ⁻¹ᵁ W r) (W := W)
        rfl (fun _ => le_refl _) 2 1 cX α =
      HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback (by rw [Category.assoc, hιs])
          (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
            hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le (fun r => j ⁻¹ᵁ W r) α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2)) :=
  dvr_cechPullback_comp (f := j) (g := projMapFromGlue hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01)
    (sX := j ≫ G.sX) (sY := G.sX) (sZ := sTH hH'_hom)
    rfl (projMapFromGlue_comp_sTH hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01)
    (U := fun r => j ⁻¹ᵁ W32 hH'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 r)
    (V := W32 hH'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01)
    (W := fun r => (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (fun _ => le_refl _) (W32_le_preimage_cov16 hH'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01)
    2 1 (fun β => omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (β m)).2)) α

private def dvr_phi0 {D M_fld : Type} [CommRing D] [CommRing M_fld]
    [Algebra K D] [Algebra K M_fld] [Algebra D[X] M_fld] [IsScalarTower K D[X] M_fld] :
    ↥(integralClosure D[X] M_fld) →ₐ[K] M_fld :=
  { __ := (integralClosure D[X] M_fld).val.toRingHom
    commutes' := fun c => by
      change (algebraMap K ↥(integralClosure D[X] M_fld) c).1 = algebraMap K M_fld c
      rw [IsScalarTower.algebraMap_apply K D[X] ↥(integralClosure D[X] M_fld),
        Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply K D[X] M_fld] }

private def dvr_phi1 {D M_fld : Type} [CommRing D] [CommRing M_fld]
    [Algebra K D] [Algebra K M_fld] [Algebra D[T;T⁻¹] M_fld] [IsScalarTower K D[T;T⁻¹] M_fld] :
    ↥(P1InfSubalg K D M_fld) →ₐ[K] M_fld :=
  { __ := (P1InfSubalg K D M_fld).val.toRingHom
    commutes' := fun _ => rfl }

private lemma dvr_he01_left_val
    {D F M_fld : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F] [Field M_fld]
    [Algebra K D] [Algebra K F] [Algebra K M_fld]
    [Algebra D LGamma] [Algebra D F] [Algebra LGamma F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra F M_fld] [Algebra D[X] M_fld] [Algebra D[T;T⁻¹] M_fld]
    [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K D LGamma]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower K F M_fld] [IsScalarTower K D[X] M_fld] [IsScalarTower K D[T;T⁻¹] M_fld]
    [IsScalarTower K LGamma[X] M_fld] [IsScalarTower K LGamma[T;T⁻¹] M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M_fld] [IsScalarTower D[T;T⁻¹] F M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F] [IsScalarTower LGamma[X] F M_fld] [IsScalarTower LGamma[T;T⁻¹] F M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    [IsFractionRing D LGamma]
    (hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ)
    (x : ↥(integralClosure LGamma[X] M_fld)) :
    ((integralP1OverlapEquivL (M := M_fld) hLF ϖ hϖ)
      (HodgeComputer.CechDeRham.secRes (integralP1J K D M_fld ϖ ≫ (integralP1GlueData K D M_fld).sX)
        (show integralP1J K D M_fld ϖ ⁻¹ᵁ ((integralP1GlueData K D M_fld).U₀ ⊓ (integralP1GlueData K D M_fld).U₁) ≤
          integralP1J K D M_fld ϖ ⁻¹ᵁ (integralP1GlueData K D M_fld).U₀ from fun _ hx => hx.1)
        ((integralP1Equiv0L (M := M_fld) hLF ϖ hϖ).symm x))).1 = x.1 :=
  (integralP1OverlapEquivL_res_left hLF ϖ hϖ ((integralP1Equiv0L (M := M_fld) hLF ϖ hϖ).symm x)).trans
    (congrArg Subtype.val ((integralP1Equiv0L (M := M_fld) hLF ϖ hϖ).apply_symm_apply x))

private lemma dvr_he01_right_val
    {D F M_fld : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F] [Field M_fld]
    [Algebra K D] [Algebra K F] [Algebra K M_fld]
    [Algebra D LGamma] [Algebra D F] [Algebra LGamma F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra F M_fld] [Algebra D[X] M_fld] [Algebra D[T;T⁻¹] M_fld]
    [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K D LGamma]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower K F M_fld] [IsScalarTower K D[X] M_fld] [IsScalarTower K D[T;T⁻¹] M_fld]
    [IsScalarTower K LGamma[X] M_fld] [IsScalarTower K LGamma[T;T⁻¹] M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M_fld] [IsScalarTower D[T;T⁻¹] F M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F] [IsScalarTower LGamma[X] F M_fld] [IsScalarTower LGamma[T;T⁻¹] F M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    [IsFractionRing D LGamma]
    (hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ)
    (x : ↥(P1InfSubalg K LGamma M_fld)) :
    ((integralP1OverlapEquivL (M := M_fld) hLF ϖ hϖ)
      (HodgeComputer.CechDeRham.secRes (integralP1J K D M_fld ϖ ≫ (integralP1GlueData K D M_fld).sX)
        (show integralP1J K D M_fld ϖ ⁻¹ᵁ ((integralP1GlueData K D M_fld).U₀ ⊓ (integralP1GlueData K D M_fld).U₁) ≤
          integralP1J K D M_fld ϖ ⁻¹ᵁ (integralP1GlueData K D M_fld).U₁ from fun _ hx => hx.2)
        ((integralP1Equiv1L (M := M_fld) hLF ϖ hϖ).symm x))).1 = x.1 :=
  (integralP1OverlapEquivL_res_right hLF ϖ hϖ ((integralP1Equiv1L (M := M_fld) hLF ϖ hϖ).symm x)).trans
    (congrArg Subtype.val ((integralP1Equiv1L (M := M_fld) hLF ϖ hϖ).apply_symm_apply x))

private lemma dvr_hpb0
    {D F M_fld : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F] [Field M_fld]
    [Algebra K D] [Algebra K F] [Algebra K M_fld]
    [Algebra D LGamma] [Algebra D F] [Algebra LGamma F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra F M_fld] [Algebra D[X] M_fld] [Algebra D[T;T⁻¹] M_fld]
    [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K D LGamma]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower K F M_fld] [IsScalarTower K D[X] M_fld] [IsScalarTower K D[T;T⁻¹] M_fld]
    [IsScalarTower K LGamma[X] M_fld] [IsScalarTower K LGamma[T;T⁻¹] M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M_fld] [IsScalarTower D[T;T⁻¹] F M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F] [IsScalarTower LGamma[X] F M_fld] [IsScalarTower LGamma[T;T⁻¹] F M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    [IsFractionRing D LGamma]
    (hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ)
    (x : HodgeComputer.CechDeRham.Sec (integralP1GlueData K D M_fld).sX (integralP1GlueData K D M_fld).U₀) :
    ((integralP1Equiv0L (M := M_fld) hLF ϖ hϖ)
      (HodgeComputer.CechDeRham.secPullback (f := integralP1J K D M_fld ϖ)
        (sX := integralP1J K D M_fld ϖ ≫ (integralP1GlueData K D M_fld).sX)
        (sY := (integralP1GlueData K D M_fld).sX) rfl (le_refl _) x)).1 =
      dvr_phi0 (D := D) (M_fld := M_fld) ((integralP1GlueData K D M_fld).secEquiv0 x) := by
  unfold integralP1Equiv0L
  exact congrArg Subtype.val (GlueTwoAffineData.secEquivBasicOpenAway_pullback _ _ _ _ _ _ x)

private lemma dvr_hpb1
    {D F M_fld : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F] [Field M_fld]
    [Algebra K D] [Algebra K F] [Algebra K M_fld]
    [Algebra D LGamma] [Algebra D F] [Algebra LGamma F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra F M_fld] [Algebra D[X] M_fld] [Algebra D[T;T⁻¹] M_fld]
    [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K D LGamma]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower K F M_fld] [IsScalarTower K D[X] M_fld] [IsScalarTower K D[T;T⁻¹] M_fld]
    [IsScalarTower K LGamma[X] M_fld] [IsScalarTower K LGamma[T;T⁻¹] M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M_fld] [IsScalarTower D[T;T⁻¹] F M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F] [IsScalarTower LGamma[X] F M_fld] [IsScalarTower LGamma[T;T⁻¹] F M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    [IsFractionRing D LGamma]
    (hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ)
    (x : HodgeComputer.CechDeRham.Sec (integralP1GlueData K D M_fld).sX (integralP1GlueData K D M_fld).U₁) :
    ((integralP1Equiv1L (M := M_fld) hLF ϖ hϖ)
      (HodgeComputer.CechDeRham.secPullback (f := integralP1J K D M_fld ϖ)
        (sX := integralP1J K D M_fld ϖ ≫ (integralP1GlueData K D M_fld).sX)
        (sY := (integralP1GlueData K D M_fld).sX) rfl (le_refl _) x)).1 =
      dvr_phi1 (D := D) (M_fld := M_fld) ((integralP1GlueData K D M_fld).secEquiv1 x) := by
  unfold integralP1Equiv1L
  exact congrArg Subtype.val (GlueTwoAffineData.secEquivBasicOpenAway_pullback _ _ _ _ _ _ x)

private lemma dvr_geom_core {M_fld : Type} [CommRing M_fld] [Algebra K M_fld]
    (G : GlueTwoAffineData K) {X' : Scheme} (j : X' ⟶ G.scheme)
    {B0L B1L B01L : Type} {_ : Semiring B0L} {_ : Semiring B1L} {_ : Semiring B01L}
    {_ : Algebra K B0L} {_ : Algebra K B1L} {_ : Algebra K B01L}
    (e0L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀) ≃ₐ[K] B0L)
    (e1L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₁) ≃ₐ[K] B1L)
    (e01L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ (G.U₀ ⊓ G.U₁)) ≃ₐ[K] B01L)
    (val0L : B0L → M_fld) (val1L : B1L → M_fld) (val01L : B01L → M_fld)
    (φ₀ : G.B₀ →ₐ[K] M_fld) (φ₁ : G.B₁ →ₐ[K] M_fld)
    (H' P4' : MvPolynomial (Fin 4) K)
    (hH'_hom : H'.IsHomogeneous 6) (hP4'_hom : P4'.IsHomogeneous 4)
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    (z₀ : Fin 5 → G.B₀)
    (hz₀_cube : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H' = 0)
    (hz0_0 : z₀ 0 = 1)
    (z₁ : Fin 5 → G.B₁)
    (hz₁_cube : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H' = 0)
    (hz1_1 : z₁ 1 = 1)
    (hz01 : ∀ s : Fin 5, G.inc₀ (z₀ s) = (G.inc₀ G.s₀) ^ wt5 s * G.inc₁ (z₁ s))
    (hz0M_cube : φ₀ (z₀ 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => φ₀ (z₀ j.castSucc)) H' = 0)
    (hz1M_cube : φ₁ (z₁ 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => φ₁ (z₁ j.castSucc)) H' = 0)
    {P0L P1L : Prop} (hP0L : P0L) (hP1L : P1L)
    (he01_left_val : ∀ x : B0L,
      val01L (e01L (HodgeComputer.CechDeRham.secRes (j ≫ G.sX)
        (show j ⁻¹ᵁ (G.U₀ ⊓ G.U₁) ≤ j ⁻¹ᵁ G.U₀ from fun _ hx => hx.1) (e0L.symm x))) = val0L x)
    (he01_right_val : ∀ x : B1L,
      val01L (e01L (HodgeComputer.CechDeRham.secRes (j ≫ G.sX)
        (show j ⁻¹ᵁ (G.U₀ ⊓ G.U₁) ≤ j ⁻¹ᵁ G.U₁ from fun _ hx => hx.2) (e1L.symm x))) = val1L x)
    (hpb0 : ∀ x, val0L (e0L (HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ G.sX) (sY := G.sX) rfl (le_refl _) x)) =
      φ₀ (G.secEquiv0 x))
    (hpb1 : ∀ x, val1L (e1L (HodgeComputer.CechDeRham.secPullback (f := j) (sX := j ≫ G.sX) (sY := G.sX) rfl (le_refl _) x)) =
      φ₁ (G.secEquiv1 x)) :
    ∃ (W : Fin 32 → G.scheme.Opens) (cX : HodgeComputer.CechDeRham.cechObj G.sX W 2 1)
      (ι : G.scheme ⟶ THScheme hH'_hom) (hιs : ι ≫ sTH hH'_hom = G.sX)
      (hWL_cov : ∀ r : Fin 32, j ⁻¹ᵁ W r ≤ (j ≫ ι) ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
      (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
        j ⁻¹ᵁ G.U₀ ≤ (j ≫ ι) ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
      (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
        j ⁻¹ᵁ G.U₁ ≤ (j ≫ ι) ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1)),
      (∀ r : Fin 32, IsAffineOpen (W r)) ∧ (⨆ r : Fin 32, W r = ⊤) ∧
      HodgeComputer.CechDeRham.cechDiff G.sX W 2 1 cX = 0 ∧
      P0L ∧ P1L ∧
      (∀ x : B0L,
        val01L (e01L (HodgeComputer.CechDeRham.secRes (j ≫ G.sX)
          (show j ⁻¹ᵁ (G.U₀ ⊓ G.U₁) ≤ j ⁻¹ᵁ G.U₀ from fun _ hx => hx.1) (e0L.symm x))) = val0L x) ∧
      (∀ x : B1L,
        val01L (e01L (HodgeComputer.CechDeRham.secRes (j ≫ G.sX)
          (show j ⁻¹ᵁ (G.U₀ ⊓ G.U₁) ≤ j ⁻¹ᵁ G.U₁ from fun _ hx => hx.2) (e1L.symm x))) = val1L x) ∧
      (∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
        val0L (e0L (HodgeComputer.CechDeRham.secPullback (by rw [Category.assoc, hιs]) hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf))) =
          evalCyclic H' (fun s => φ₀ (z₀ s)) hz0M_cube f) ∧
      (∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
        val1L (e1L (HodgeComputer.CechDeRham.secPullback (by rw [Category.assoc, hιs]) hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf))) =
          evalCyclic H' (fun s => φ₁ (z₁ s)) hz1M_cube f) ∧
      (∀ α : Fin 2 → Fin 32,
        FptCech.cechPullback (f := j) (sX' := j ≫ G.sX) (sX := G.sX) (V := fun r => j ⁻¹ᵁ W r) (W := W)
            rfl (fun _ => le_refl _) 2 1 cX α =
          HodgeComputer.CechDeRham.deRhamMap
            (HodgeComputer.CechDeRham.secPullback (by rw [Category.assoc, hιs]) (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
              hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le (fun r => j ⁻¹ᵁ W r) α m hx))) 2
            (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2))) :=
  ⟨W32 hH'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01,
    pulledCocycle32 hH'_hom hP4'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01,
    projMapFromGlue hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01,
    projMapFromGlue_comp_sTH hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01,
    fun r _ hx => W32_le_preimage_cov16 hH'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 r hx,
    fun _ hx => U0_le_preimage_projMapFromGlue_Z0 hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 hx,
    fun _ hx => U1_le_preimage_projMapFromGlue_Z1 hH'_hom G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 hx,
    W32_isAffine hH'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01,
    W32_covers hH'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01,
    cechDiff_pulledCocycle32 hH'_hom hP4'_hom isUnit_six_K hH'_sm G z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01,
    hP0L, hP1L, he01_left_val, he01_right_val,
    fun f hf => dvr_hpull0_val hH'_hom G j e0L val0L φ₀ hpb0 z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 hz0M_cube f hf,
    fun f hf => dvr_hpull1_val hH'_hom G j e1L val1L φ₁ hpb1 z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 hz1M_cube f hf,
    fun α => dvr_hcL hH'_hom hP4'_hom hH'_sm G j z₀ hz₀_cube hz0_0 z₁ hz₁_cube hz1_1 hz01 α⟩

/-- Geometric cover, map, and Čech cocycle pullback on `integralP1GlueData`. -/
private theorem exists_dvr_oneForm_component_geom
    {D F M_fld : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F] [Field M_fld]
    [Algebra K D] [Algebra K F] [Algebra K M_fld]
    [Algebra D LGamma] [Algebra D F] [Algebra LGamma F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra F M_fld] [Algebra D[X] M_fld] [Algebra D[T;T⁻¹] M_fld]
    [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K D LGamma]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower K F M_fld] [IsScalarTower K D[X] M_fld] [IsScalarTower K D[T;T⁻¹] M_fld]
    [IsScalarTower K LGamma[X] M_fld] [IsScalarTower K LGamma[T;T⁻¹] M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M_fld] [IsScalarTower D[T;T⁻¹] F M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F] [IsScalarTower LGamma[X] F M_fld] [IsScalarTower LGamma[T;T⁻¹] F M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    [IsFractionRing D LGamma]
    (hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ)
    (H' P4' : MvPolynomial (Fin 4) K)
    (hH'_hom : H'.IsHomogeneous 6) (hP4'_hom : P4'.IsHomogeneous 4)
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    (z0M z1M : Fin 5 → M_fld)
    (hz0M_0 : z0M 0 = 1) (hz1M_1 : z1M 1 = 1)
    (hScale_M : ∀ s : Fin 5, z0M s = (algebraMap D[X] M_fld Polynomial.X) ^ wt5 s * z1M s)
    (hint_z0 : ∀ s : Fin 5, z0M s ∈ integralClosure D[X] M_fld)
    (hint_z1 : ∀ s : Fin 5, z1M s ∈ P1InfSubalg K D M_fld)
    (hz0M_cube : z0M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0M j.castSucc) H' = 0)
    (hz1M_cube : z1M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1M j.castSucc) H' = 0) :
    let G := integralP1GlueData K D M_fld
    let j := integralP1J K D M_fld ϖ
    let e0L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀) ≃ₐ[K] ↥(integralClosure LGamma[X] M_fld) :=
      integralP1Equiv0L hLF ϖ hϖ
    let e1L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₁) ≃ₐ[K] ↥(P1InfSubalg K LGamma M_fld) :=
      integralP1Equiv1L hLF ϖ hϖ
    let e01L : HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ (G.U₀ ⊓ G.U₁)) ≃ₐ[K] ↥(integralClosure LGamma[T;T⁻¹] M_fld) :=
      integralP1OverlapEquivL (M := M_fld) hLF ϖ hϖ
    ∃ (W : Fin 32 → G.scheme.Opens) (cX : HodgeComputer.CechDeRham.cechObj G.sX W 2 1)
      (ι : G.scheme ⟶ THScheme hH'_hom) (hιs : ι ≫ sTH hH'_hom = G.sX)
      (hWL_cov : ∀ r : Fin 32, j ⁻¹ᵁ W r ≤ (j ≫ ι) ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
      (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
        j ⁻¹ᵁ G.U₀ ≤ (j ≫ ι) ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
      (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
        j ⁻¹ᵁ G.U₁ ≤ (j ≫ ι) ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1)),
      (∀ r : Fin 32, IsAffineOpen (W r)) ∧ (⨆ r : Fin 32, W r = ⊤) ∧
      HodgeComputer.CechDeRham.cechDiff G.sX W 2 1 cX = 0 ∧
      (∀ s : Fin 5, z0M s ∈ integralClosure LGamma[X] M_fld) ∧
      (∀ s : Fin 5, z1M s ∈ P1InfSubalg K LGamma M_fld) ∧
      (∀ x : ↥(integralClosure LGamma[X] M_fld),
        (e01L (HodgeComputer.CechDeRham.secRes (j ≫ G.sX)
          (show j ⁻¹ᵁ (G.U₀ ⊓ G.U₁) ≤ j ⁻¹ᵁ G.U₀ from fun _ hx => hx.1) (e0L.symm x))).1 = x.1) ∧
      (∀ x : ↥(P1InfSubalg K LGamma M_fld),
        (e01L (HodgeComputer.CechDeRham.secRes (j ≫ G.sX)
          (show j ⁻¹ᵁ (G.U₀ ⊓ G.U₁) ≤ j ⁻¹ᵁ G.U₁ from fun _ hx => hx.2) (e1L.symm x))).1 = x.1) ∧
      (∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
        (e0L (HodgeComputer.CechDeRham.secPullback (by rw [Category.assoc, hιs]) hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf))).1 =
          evalCyclic H' z0M hz0M_cube f) ∧
      (∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
        (e1L (HodgeComputer.CechDeRham.secPullback (by rw [Category.assoc, hιs]) hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf))).1 =
          evalCyclic H' z1M hz1M_cube f) ∧
      (∀ α : Fin 2 → Fin 32,
        FptCech.cechPullback (f := j) (sX' := j ≫ G.sX) (sX := G.sX) (V := fun r => j ⁻¹ᵁ W r) (W := W)
            rfl (fun _ => le_refl _) 2 1 cX α =
          HodgeComputer.CechDeRham.deRhamMap
            (HodgeComputer.CechDeRham.secPullback (by rw [Category.assoc, hιs]) (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
              hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le (fun r => j ⁻¹ᵁ W r) α m hx))) 2
            (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2))) := by
  intro G j e0L e1L e01L
  have hLM := integralP1_hLM (K := K) (D := D) (L := LGamma) (F := F) (M := M_fld) hLF
  have hDL := integralP1_hDL (K := K) (D := D) (L := LGamma) (M := M_fld) hLM
  have hDL_inf := integralP1_hDL_inf (K := K) (D := D) (L := LGamma) (M := M_fld) hLM
  let z₀ : Fin 5 → G.B₀ := fun s => ⟨z0M s, hint_z0 s⟩
  let z₁ : Fin 5 → G.B₁ := fun s => ⟨z1M s, hint_z1 s⟩
  have hz₀_cube : z₀ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₀ j.castSucc) H' = 0 :=
    dvr_hz_cube_of_algHom (dvr_phi0 (D := D) (M_fld := M_fld)) (fun _ _ h => Subtype.ext h) H' z₀ hz0M_cube
  have hz₁_cube : z₁ 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z₁ j.castSucc) H' = 0 :=
    dvr_hz_cube_of_algHom (dvr_phi1 (D := D) (M_fld := M_fld)) (fun _ _ h => Subtype.ext h) H' z₁ hz1M_cube
  exact dvr_geom_core G j e0L e1L e01L Subtype.val Subtype.val Subtype.val
    (dvr_phi0 (D := D) (M_fld := M_fld)) (dvr_phi1 (D := D) (M_fld := M_fld))
    H' P4' hH'_hom hP4'_hom hH'_sm
    z₀ hz₀_cube (Subtype.ext hz0M_0) z₁ hz₁_cube (Subtype.ext hz1M_1) (fun s => Subtype.ext (hScale_M s))
    hz0M_cube hz1M_cube
    (fun s => dvr_hint_z0L hDL (hint_z0 s)) (fun s => dvr_hint_z1L hDL_inf (hint_z1 s))
    (dvr_he01_left_val (M_fld := M_fld) hLF ϖ hϖ) (dvr_he01_right_val (M_fld := M_fld) hLF ϖ hϖ)
    (dvr_hpb0 (M_fld := M_fld) hLF ϖ hϖ) (dvr_hpb1 (M_fld := M_fld) hLF ϖ hϖ)

private theorem regGeomBundle_proof : RegGeomBundle where
  evalCyclic_algHom_apply := @evalCyclic_algHom_apply
  exists_dvr_oneForm_component_geom := @exists_dvr_oneForm_component_geom

end RegGeomProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegGeomBundle :=
  FptGlobalOneForm.regGeomBundle_proof
