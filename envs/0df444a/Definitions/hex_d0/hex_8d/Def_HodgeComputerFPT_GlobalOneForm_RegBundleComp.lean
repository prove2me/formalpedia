-- Prove2me | Definitions.hex_d0.hex_8d.Def_HodgeComputerFPT_GlobalOneForm_RegBundleComp
-- name    : HodgeComputerFPT_GlobalOneForm_RegBundleComp
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:52:46.054037+00:00
-- url     : https://prove2.me/theorems/d08dfeda-d63e-5ce5-9b34-ccaa685b8148
-- title:
--   HodgeComputer definitions: GlobalOneForm RegBundleComp
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_RegBundleComp` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_98.hex_56.Def_HodgeComputerFPT_GlobalOneForm_RegDefs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

/-- Bundled Part 4B-2 Step 5a (generic-fiber lift & Laurent trace bridge). -/
structure RegLiftTraceBundle : Prop where
  dvr_comp_lift_and_trace : ∀ {XL : Scheme} {sXL : XL ⟶ Spec (CommRingCat.of K)}
    {F M_fld B0L B1L B01L : Type} [Field F] [Field M_fld] [CharZero F]
    [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K F] [Algebra K M_fld] [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma F] [Algebra LGamma M_fld]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra F M_fld] [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [Algebra B01L M_fld]
    [IsScalarTower K LGamma F] [IsScalarTower K LGamma M_fld]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
    [IsScalarTower LGamma F M_fld] [IsScalarTower LGamma LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K F M_fld] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower LGamma[X] F M_fld] [IsScalarTower LGamma[T;T⁻¹] F M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K B01L M_fld]
    [FiniteDimensional F M_fld]
    (bL : Module.Basis (Fin 1) LGamma (KaehlerDifferential K LGamma))
    (M : Matrix (Fin 4) (Fin 4) K) (_hM : IsUnit M.det)
    {H' P4' : MvPolynomial (Fin 4) K}
    (hH'_hom : H'.IsHomogeneous 6) (hP4'_hom : P4'.IsHomogeneous 4)
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    (_hH'_eq : H' = linChangeHom M FptSymbols.genericH)
    (_hP4'_eq : P4' = linChangeHom M (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2))
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (_hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (ιL : XL ⟶ THScheme hH'_hom) (hιLs : ιL ≫ sTH hH'_hom = sXL)
    (WL : Fin 32 → XL.Opens) (U0L U1L U01L : XL.Opens)
    (h01_le : U01L ≤ U0L ⊓ U1L) (_h01_ge : U0L ⊓ U1L ≤ U01L)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
      U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1))
    (e0L : HodgeComputer.CechDeRham.Sec sXL U0L ≃ₐ[K] B0L)
    (e1L : HodgeComputer.CechDeRham.Sec sXL U1L ≃ₐ[K] B1L)
    (e01L_nat : HodgeComputer.CechDeRham.Sec sXL U01L ≃ₐ[K] B01L)
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (valB0L : B0L →ₐ[LGamma] M_fld) (valB1L : B1L →ₐ[LGamma] M_fld) (valB01L : B01L →ₐ[LGamma] M_fld)
    (_hvalB0L_inj : Function.Injective valB0L) (_hvalB1L_inj : Function.Injective valB1L)
    (_hvalB01L_inj : Function.Injective valB01L)
    (_hinc0 : ∀ x : B0L, valB01L (inc0_01 x) = valB0L x)
    (_hinc1 : ∀ x : B1L, valB01L (inc1_01 x) = valB1L x)
    (_hval01_alg : ∀ x : B01L, algebraMap B01L M_fld x = valB01L x)
    (_he01_nat_left : ∀ x : B0L, e01L_nat (HodgeComputer.CechDeRham.secRes sXL (h01_le.trans inf_le_left) (e0L.symm x)) = inc0_01 x)
    (_he01_nat_right : ∀ x : B1L, e01L_nat (HodgeComputer.CechDeRham.secRes sXL (h01_le.trans inf_le_right) (e1L.symm x)) = inc1_01 x)
    (u₂ u₃ Jinv : M_fld)
    (_hTM_ne : algebraMap LGamma[X] M_fld Polynomial.X ≠ 0)
    (z0M z1M : Fin 5 → M_fld)
    (_hz0M : z0M = ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃,
      -MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
        (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))])
    (_hz1M : z1M = ![(algebraMap LGamma[X] M_fld Polynomial.X)⁻¹, 1,
      (algebraMap LGamma[X] M_fld Polynomial.X)⁻¹ * u₂,
      (algebraMap LGamma[X] M_fld Polynomial.X)⁻¹ * u₃,
      (algebraMap LGamma[X] M_fld Polynomial.X)⁻¹ ^ 2 * z0M 4])
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (_hz0B0L : ∀ s : Fin 5, valB0L (z0B0L s) = z0M s)
    (_hz1B1L : ∀ s : Fin 5, valB1L (z1B1L s) = z1M s)
    (_hQ2_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz0M_cube : z0M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0M j.castSucc) H' = 0)
    (hz1M_cube : z1M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1M j.castSucc) H' = 0)
    (_hpull0_val : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      valB0L (e0L (HodgeComputer.CechDeRham.secPullback hιLs hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf))) =
        evalCyclic H' z0M hz0M_cube f)
    (_hpull1_val : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      valB1L (e1L (HodgeComputer.CechDeRham.secPullback hιLs hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf))) =
        evalCyclic H' z1M hz1M_cube f)
    (_hdt_eq : inc1_01 (algebraMap LGamma B1L tParamL) = inc0_01 (algebraMap LGamma B0L tParamL))
    (cL : HodgeComputer.CechDeRham.cechObj sXL WL 2 1)
    (_hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιLs (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2)))
    (_hJinv_M : Jinv *
      (MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) h_L)) -
       MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) h_L))) = 1),
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let vM : Fin 4 → M_fld := ![1, algebraMap F M_fld zF, u₂, u₃]
    let ML := M.map (algebraMap K LGamma)
    let numM : M_fld :=
      MvPolynomial.aeval vM ((A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) *
        linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1))
    ∃ L_lift : FptCech.TwoOpenLift sXL U0L U1L WL 2 cL,
      FptCech.deRhamTrace K F M_fld 2
        (HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K B01L M_fld) 2
          (HodgeComputer.CechDeRham.deRhamMap (e01L_nat.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sXL h01_le)) 2 L_lift.θ₀inf)) =
        (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 * Algebra.trace F M_fld (numM * Jinv))) •
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL)

/-- Bundled Part 4B-2 Step 5b (component DVR 1-form regularity). -/
structure RegCompBundle : Prop where
  exists_dvr_oneForm_component : ∀ {D F M_fld : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F] [Field M_fld]
    [Algebra K D] [Algebra K F] [Algebra K M_fld]
    [Algebra D LGamma] [Algebra D F] [Algebra LGamma F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra F M_fld] [Algebra D[X] M_fld] [Algebra D[T;T⁻¹] M_fld]
    [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [Algebra LGamma M_fld]
    [IsScalarTower K D LGamma] [IsScalarTower K LGamma F] [IsScalarTower K LGamma M_fld]
    [IsScalarTower LGamma F M_fld] [IsScalarTower LGamma LGamma[X] F]
    [IsScalarTower LGamma LGamma[X] M_fld] [IsScalarTower LGamma LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower K F M_fld] [IsScalarTower K D[X] M_fld] [IsScalarTower K D[T;T⁻¹] M_fld]
    [IsScalarTower K LGamma[X] M_fld] [IsScalarTower K LGamma[T;T⁻¹] M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M_fld] [IsScalarTower D[T;T⁻¹] F M_fld]
    [IsScalarTower D[X] D[T;T⁻¹] M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F] [IsScalarTower LGamma[X] F M_fld] [IsScalarTower LGamma[T;T⁻¹] F M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    [IsFractionRing D LGamma] [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [IsFractionRing LGamma[X] F] [IsFractionRing LGamma[T;T⁻¹] F]
    [FiniteDimensional F M_fld]
    (_hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ϖ : D) (_hϖ : Irreducible ϖ)
    (M : Matrix (Fin 4) (Fin 4) K) (_hM : IsUnit M.det)
    {m : ℕ} (_hm : 3 ≤ m)
    {H₂D H₃D : MvPolynomial (Fin 4) D}
    (_hH₂_mem : MvPolynomial.map (algebraMap D LGamma) H₂D ∈
      Ideal.span ({linChangeHom (M.map (algebraMap K LGamma)) Q2_L,
        linChangeHom (M.map (algebraMap K LGamma)) h_L} : Set (MvPolynomial (Fin 4) LGamma)))
    (_hH₂_hom : H₂D.IsHomogeneous m) (_hH₂_no3 : ∀ e ∈ H₂D.support, e 3 = 0)
    (_hH₂_mon : H₂D.coeff (Finsupp.single 2 m) = 1)
    (_hH₃_mem : MvPolynomial.map (algebraMap D LGamma) H₃D ∈
      Ideal.span ({linChangeHom (M.map (algebraMap K LGamma)) Q2_L,
        linChangeHom (M.map (algebraMap K LGamma)) h_L} : Set (MvPolynomial (Fin 4) LGamma)))
    (_hH₃_hom : H₃D.IsHomogeneous m) (_hH₃_no2 : ∀ e ∈ H₃D.support, e 2 = 0)
    (_hH₃_mon : H₃D.coeff (Finsupp.single 3 m) = 1)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (_hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (u₂ u₃ Jinv : M_fld)
    (_hQ2_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hJinv_M : Jinv *
      (MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) h_L)) -
       MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) h_L))) = 1),
    haveI : Algebra.FormallyEtale D LGamma :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
    let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let vM : Fin 4 → M_fld := ![1, algebraMap F M_fld zF, u₂, u₃]
    let ML := M.map (algebraMap K LGamma)
    let numM : M_fld :=
      MvPolynomial.aeval vM ((A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) *
        linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1))
    ∃ (ηD : KaehlerDifferential K D) (ωL : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2),
      deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηD) = FptCech.laurentRes bL ωL ∧
      HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωL =
        (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 * Algebra.trace F M_fld (numM * Jinv))) •
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL)

end FptGlobalOneForm


