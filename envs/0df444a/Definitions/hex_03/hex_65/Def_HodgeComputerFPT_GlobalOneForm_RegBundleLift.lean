-- Prove2me | Definitions.hex_03.hex_65.Def_HodgeComputerFPT_GlobalOneForm_RegBundleLift
-- name    : HodgeComputerFPT_GlobalOneForm_RegBundleLift
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:50:47.314912+00:00
-- url     : https://prove2.me/theorems/03652b98-19c2-57a9-907f-fc05beda9ef4
-- title:
--   HodgeComputer definitions: GlobalOneForm RegBundleLift
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_RegBundleLift` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_98.hex_56.Def_HodgeComputerFPT_GlobalOneForm_RegDefs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

/-- Bundled Part 4B-2 Step 4a (chart-1 equations & generic-fiber `TwoOpenLift`). -/
structure RegLiftBundle : Prop where
  dvr_comp_B1L_eqs : ∀ {M_fld B0L B1L B01L : Type} [Field M_fld] [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K M_fld] [Algebra LGamma M_fld] [IsScalarTower K LGamma M_fld]
    [Algebra K B0L] [Algebra LGamma B0L] [IsScalarTower K LGamma B0L]
    [Algebra K B1L] [Algebra LGamma B1L] [IsScalarTower K LGamma B1L]
    [Algebra K B01L] [Algebra LGamma B01L] [IsScalarTower K LGamma B01L]
    (valB0L : B0L →ₐ[LGamma] M_fld) (valB1L : B1L →ₐ[LGamma] M_fld) (valB01L : B01L →ₐ[LGamma] M_fld)
    (_hvalB1L_inj : Function.Injective valB1L) (_hvalB01L_inj : Function.Injective valB01L)
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (_hinc0 : ∀ x, valB01L (inc0_01 x) = valB0L x) (_hinc1 : ∀ x, valB01L (inc1_01 x) = valB1L x)
    (M : Matrix (Fin 4) (Fin 4) K)
    (TM SM u₂ u₃ : M_fld) (_hTS_M : TM * SM = 1)
    (z0M z1M : Fin 5 → M_fld)
    (_hz0M : z0M = ![1, TM, u₂, u₃, -MvPolynomial.aeval ![1, TM, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))])
    (_hz1M : z1M = ![SM, 1, SM * u₂, SM * u₃, SM ^ 2 * z0M 4])
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (_hz0B0L : ∀ s, valB0L (z0B0L s) = z0M s) (_hz1B1L : ∀ s, valB1L (z1B1L s) = z1M s)
    (_hQ2_M : MvPolynomial.aeval ![1, TM, u₂, u₃] (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_M : MvPolynomial.aeval ![1, TM, u₂, u₃] (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0),
    let ML := M.map (algebraMap K LGamma)
    (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom ML Q2_L) = 0) ∧
    (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom ML h_L) = 0) ∧
    (z1B1L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1))) ∧
    (∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P)) ∧
    (∀ {d : ℕ} {P : MvPolynomial (Fin 4) K}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
  dvr_comp_twoOpenLift : ∀ {XL : Scheme} {sXL : XL ⟶ Spec (CommRingCat.of K)}
    {B0L B1L B01L : Type} [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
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
    (WL : Fin 32 → XL.Opens) (U0L U1L : XL.Opens)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
      U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1))
    (e0L : HodgeComputer.CechDeRham.Sec sXL U0L ≃ₐ[K] B0L)
    (e1L : HodgeComputer.CechDeRham.Sec sXL U1L ≃ₐ[K] B1L)
    (e01L : HodgeComputer.CechDeRham.Sec sXL (U0L ⊓ U1L) ≃ₐ[K] B01L)
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (_he01_left : ∀ x : B0L, e01L (HodgeComputer.CechDeRham.secRes sXL inf_le_left (e0L.symm x)) = inc0_01 x)
    (_he01_right : ∀ x : B1L, e01L (HodgeComputer.CechDeRham.secRes sXL inf_le_right (e1L.symm x)) = inc1_01 x)
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (_hz0_0 : z0B0L 0 = 1) (_hz1_1 : z1B1L 1 = 1)
    (_hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (_hQ2_B1L : MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_B1L : MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hz4_B1L : z1B1L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (hnc0_cube : z0B0L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) H' = 0)
    (hnc1_cube : z1B1L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) H' = 0)
    (_hpull0_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιLs hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf) =
        e0L.symm (evalCyclic H' z0B0L hnc0_cube f))
    (_hpull1_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιLs hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf) =
        e1L.symm (evalCyclic H' z1B1L hnc1_cube f))
    (_hTS_01 : inc0_01 (z0B0L 1) * inc1_01 (z1B1L 0) = 1)
    (_hdt_eq : inc1_01 (algebraMap LGamma B1L tParamL) = inc0_01 (algebraMap LGamma B0L tParamL))
    (_hz2_sc : inc1_01 (z1B1L 2) = inc1_01 (z1B1L 0) * inc0_01 (z0B0L 2))
    (_hz3_sc : inc1_01 (z1B1L 3) = inc1_01 (z1B1L 0) * inc0_01 (z0B0L 3))
    (_hz4_sc : inc1_01 (z1B1L 4) = inc1_01 (z1B1L 0) ^ 2 * inc0_01 (z0B0L 4))
    (_hscale_01 : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (_hscale_01_K : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) K}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (cL : HodgeComputer.CechDeRham.cechObj sXL WL 2 1)
    (_hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιLs (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2))),
    ∃ (c23_0 c31_0 c12_0 : B0L) (L_lift : FptCech.TwoOpenLift sXL U0L U1L WL 2 cL),
      (c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
        c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
        c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1) ∧
      HodgeComputer.CechDeRham.deRhamMap (e01L.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sXL (fun _ hx => hx))) 2 L_lift.θ₀inf =
        dvrDeRhamSmul (inc1_01 (z1B1L 0) ^ 37 * inc0_01 ((MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 2) *
            MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 3) -
          MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 3) *
            MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 2)) *
          dvrRVal M z0B0L * dvrDth M z0B0L))
          (HodgeComputer.CechDeRham.deRhamMap inc0_01 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0))

/-- Bundled Part 4B-2 Step 4b (geometric DVR cover construction). -/
structure RegGeomBundle : Prop where
  evalCyclic_algHom_apply : ∀ {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (H' : MvPolynomial (Fin 4) K)
    (z : Fin 5 → A) (hz : z 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) H' = 0)
    (hz' : φ (z 4) ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => φ (z j.castSucc)) H' = 0)
    (f : CyclicGradRing K H'),
    φ (evalCyclic H' z hz f) = evalCyclic H' (fun s => φ (z s)) hz' f
  exists_dvr_oneForm_component_geom : ∀ {D F M_fld : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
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
    (_hz0M_0 : z0M 0 = 1) (_hz1M_1 : z1M 1 = 1)
    (_hScale_M : ∀ s : Fin 5, z0M s = (algebraMap D[X] M_fld Polynomial.X) ^ wt5 s * z1M s)
    (_hint_z0 : ∀ s : Fin 5, z0M s ∈ integralClosure D[X] M_fld)
    (_hint_z1 : ∀ s : Fin 5, z1M s ∈ P1InfSubalg K D M_fld)
    (hz0M_cube : z0M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0M j.castSucc) H' = 0)
    (hz1M_cube : z1M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1M j.castSucc) H' = 0),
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
            (HodgeComputer.CechDeRham.secPullback (by rw [Category.assoc, hιs]) (fun x hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
              hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le (fun r => j ⁻¹ᵁ W r) α m hx))) 2
            (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2)))

end FptGlobalOneForm


