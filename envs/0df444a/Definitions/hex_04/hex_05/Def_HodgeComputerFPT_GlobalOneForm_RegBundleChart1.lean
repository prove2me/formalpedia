-- Prove2me | Definitions.hex_04.hex_05.Def_HodgeComputerFPT_GlobalOneForm_RegBundleChart1
-- name    : HodgeComputerFPT_GlobalOneForm_RegBundleChart1
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:48:04.350181+00:00
-- url     : https://prove2.me/theorems/04056050-6f2e-5d0b-a460-36bdef4f49fc
-- title:
--   HodgeComputer definitions: GlobalOneForm RegBundleChart1
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_RegBundleChart1` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_98.hex_56.Def_HodgeComputerFPT_GlobalOneForm_RegDefs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

/-- Bundled Part 4B-2 Step 2 (chart-1 coboundary & overlap scaling). -/
structure RegChart1Bundle : Prop where
  dvr_comp_hbinf : ∀ (M : Matrix (Fin 4) (Fin 4) K)
    {H' P4' : MvPolynomial (Fin 4) K}
    {hH'_hom : H'.IsHomogeneous 6} {hP4'_hom : P4'.IsHomogeneous 4}
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (WL : Fin 32 → X.Opens) (U1L : X.Opens)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
      U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1))
    (hVr_G1 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 1))
    {B1L : Type} [CommRing B1L] [Algebra K B1L] [Algebra LGamma B1L] [IsScalarTower K LGamma B1L]
    (e1L : HodgeComputer.CechDeRham.Sec sX U1L ≃ₐ[K] B1L)
    (z1B1L : Fin 5 → B1L) (_hz1_1 : z1B1L 1 = 1)
    (_hQ2_B1L : MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_B1L : MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hz4_B1L : z1B1L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (_hR1_eq : dvrRVal M z1B1L = MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P4' * z1B1L 4)
    (hnc1_cube : z1B1L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) H' = 0)
    (_hnc1_dt : dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDtQ M z1B1L +
      (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDth M z1B1L +
      (3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDtq M z1B1L = 0)
    (_hnc1_dH : ∀ k : Fin 4, MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) (MvPolynomial.pderiv k H') =
      dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDQ M z1B1L k.castSucc +
      (dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDh M z1B1L k.castSucc +
      (3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDq M z1B1L k.castSucc)
    (_hnc1_3z4 : 3 * z1B1L 4 ^ 2 = 3 * dvrEvR1 z1B1L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2)
    (_hpull1_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιL hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf) =
        e1L.symm (evalCyclic H' z1B1L hnc1_cube f))
    (c23_1 c30_1 c02_1 : B1L)
    (_hunit_1 : c23_1 * (dvrDQ M z1B1L 2 * dvrDh M z1B1L 3 - dvrDQ M z1B1L 3 * dvrDh M z1B1L 2) +
      c30_1 * (dvrDQ M z1B1L 3 * dvrDh M z1B1L 0 - dvrDQ M z1B1L 0 * dvrDh M z1B1L 3) +
      c02_1 * (dvrDQ M z1B1L 0 * dvrDh M z1B1L 2 - dvrDQ M z1B1L 2 * dvrDh M z1B1L 0) = 1)
    (cL : HodgeComputer.CechDeRham.cechObj sX WL 2 1)
    (_hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιL (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2))),
    let binf : HodgeComputer.CechDeRham.cechObj sX (fun r => WL r ⊓ U1L) 2 0 := fun α =>
      let r := α 0
      let i := idxI (fin32Equiv r).2
      let hle : HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U1L) α ≤ U1L :=
        (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
      let hleG : letI := CyclicGradRing.gradedRing hH'_hom
          HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U1L) α ≤
            ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 1) :=
        (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (hVr_G1 r)
      let res1 := HodgeComputer.CechDeRham.secRes sX hle
      let Ginv := HodgeComputer.CechDeRham.secPullback hιL hleG (GInvSec hH'_hom i 1 le_rfl)
      (res1 (e1L.symm (dvrRVal M z1B1L)) * Ginv * res1 (e1L.symm (dvrBVec M A' 1 z1B1L i))) •
        HodgeComputer.CechDeRham.deRhamMap (res1.comp e1L.symm.toAlgHom) 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1)
    HodgeComputer.CechDeRham.cechDiff sX (fun r => WL r ⊓ U1L) 2 0 binf =
      FptCech.cechRes sX (fun _ => inf_le_left) 2 1 cL
  dvr_comp_hmu1_eq_01 : ∀ {B0L B1L B01L : Type} [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (_hz0_0 : z0B0L 0 = 1)
    (_hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (c23_0 c31_0 c12_0 : B0L) (c23_1 c30_1 c02_1 : B1L)
    (_hunit_0 : c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
      c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
      c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1)
    (_hunit_1 : c23_1 * (dvrDQ M z1B1L 2 * dvrDh M z1B1L 3 - dvrDQ M z1B1L 3 * dvrDh M z1B1L 2) +
      c30_1 * (dvrDQ M z1B1L 3 * dvrDh M z1B1L 0 - dvrDQ M z1B1L 0 * dvrDh M z1B1L 3) +
      c02_1 * (dvrDQ M z1B1L 0 * dvrDh M z1B1L 2 - dvrDQ M z1B1L 2 * dvrDh M z1B1L 0) = 1)
    (_hTS_01 : inc0_01 (z0B0L 1) * inc1_01 (z1B1L 0) = 1)
    (_hdt_eq : inc1_01 (algebraMap LGamma B1L tParamL) = inc0_01 (algebraMap LGamma B0L tParamL))
    (_hz2_sc : inc1_01 (z1B1L 2) = inc1_01 (z1B1L 0) * inc0_01 (z0B0L 2))
    (_hz3_sc : inc1_01 (z1B1L 3) = inc1_01 (z1B1L 0) * inc0_01 (z0B0L 3))
    (_hscale_01 : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P)),
    HodgeComputer.CechDeRham.deRhamMap inc1_01 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) =
      -(inc0_01 (z0B0L 1) • HodgeComputer.CechDeRham.deRhamMap inc0_01 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0))
  dvr_comp_B1_scale : ∀ {B0L B1L B01L : Type} [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (_hscale_01 : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (i : Fin 5),
    let S_B01L : B01L := inc1_01 (z1B1L 0)
    let A12_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 2)
    let A13_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 3)
    inc1_01 (dvrBVec M A' 1 z1B1L i) = S_B01L ^ (38 - wt5 i) *
      inc0_01 (A12_B0L * (dvrDtQ M z0B0L * dvrDh M z0B0L i - dvrDth M z0B0L * dvrDQ M z0B0L i) +
        A13_B0L * (dvrDth M z0B0L * dvrDq M z0B0L i - dvrDtq M z0B0L * dvrDh M z0B0L i))

end FptGlobalOneForm


