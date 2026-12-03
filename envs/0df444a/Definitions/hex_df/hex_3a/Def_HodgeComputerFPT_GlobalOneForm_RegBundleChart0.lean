-- Prove2me | Definitions.hex_df.hex_3a.Def_HodgeComputerFPT_GlobalOneForm_RegBundleChart0
-- name    : HodgeComputerFPT_GlobalOneForm_RegBundleChart0
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:47:12.424223+00:00
-- url     : https://prove2.me/theorems/df3abfb2-115e-5750-81de-5076840e1561
-- title:
--   HodgeComputer definitions: GlobalOneForm RegBundleChart0
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_RegBundleChart0` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_98.hex_56.Def_HodgeComputerFPT_GlobalOneForm_RegDefs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

/-- Bundled Part 4B-2 Step 1 (integrality, chart-0/1 relations, chart-0 coboundary). -/
structure RegChart0Bundle : Prop where
  dvr_comp_integrality : ∀ {D M_fld : Type} [CommRing D] [IsDomain D] [Field M_fld]
    [Algebra K D] [Algebra K M_fld] [Algebra D LGamma]
    [Algebra D[X] M_fld] [Algebra D[T;T⁻¹] M_fld]
    [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld] [Algebra LGamma M_fld]
    [IsScalarTower K D LGamma] [IsScalarTower K LGamma M_fld]
    [IsScalarTower LGamma LGamma[X] M_fld] [IsScalarTower LGamma LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K D[X] M_fld] [IsScalarTower K D[T;T⁻¹] M_fld]
    [IsScalarTower K LGamma[X] M_fld] [IsScalarTower K LGamma[T;T⁻¹] M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    (_hDL : ∀ p : D[X], algebraMap LGamma[X] M_fld (Polynomial.map (algebraMap D LGamma) p) = algebraMap D[X] M_fld p)
    (_hDL_inf : ∀ p : D[X], invPolyToM K LGamma M_fld (Polynomial.map (algebraMap D LGamma) p) = invPolyToM K D M_fld p)
    (M : Matrix (Fin 4) (Fin 4) K)
    {m : ℕ} {H₂D H₃D : MvPolynomial (Fin 4) D}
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
    (u₂ u₃ : M_fld) (_hTM_ne : algebraMap LGamma[X] M_fld Polynomial.X ≠ 0)
    (_hQ2_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0),
    let TM : M_fld := algebraMap LGamma[X] M_fld Polynomial.X
    let SM : M_fld := TM⁻¹
    let Q1' := linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)
    let H' := linChangeHom M FptSymbols.genericH
    let z0M : Fin 5 → M_fld := ![1, TM, u₂, u₃, -MvPolynomial.aeval ![1, TM, u₂, u₃] Q1']
    let z1M : Fin 5 → M_fld := ![SM, 1, SM * u₂, SM * u₃, SM ^ 2 * z0M 4]
    (∀ s : Fin 5, IsIntegral D[X] (z0M s)) ∧
    (∀ s : Fin 5, z1M s ∈ P1InfSubalg K D M_fld) ∧
    (z0M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0M j.castSucc) H' = 0) ∧
    (z1M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1M j.castSucc) H' = 0)
  dvr_comp_rel_eul_chart0 : ∀ {B : Type} [CommRing B] [Algebra K B] [Algebra LGamma B] [IsScalarTower K LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z : Fin 5 → B) (_hz0 : z 0 = 1)
    (_hQ2 : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hz4 : z 4 = -MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))),
    let dt := KaehlerDifferential.D K B (algebraMap LGamma B tParamL)
    let ω : Fin 5 → KaehlerDifferential K B := fun s => KaehlerDifferential.D K B (z s)
    let MR1 := M.map (algebraMap K R1)
    (dvrDtQ M z • dt + dvrDQ M z 1 • ω 1 + dvrDQ M z 2 • ω 2 + dvrDQ M z 3 • ω 3 = 0) ∧
    (dvrDth M z • dt + dvrDh M z 1 • ω 1 + dvrDh M z 2 • ω 2 + dvrDh M z 3 • ω 3 = 0) ∧
    (ω 4 = -(dvrDtq M z • dt + dvrDq M z 1 • ω 1 + dvrDq M z 2 • ω 2 + dvrDq M z 3 • ω 3)) ∧
    (dvrDQ M z 0 = -(z 1 * dvrDQ M z 1 + z 2 * dvrDQ M z 2 + z 3 * dvrDQ M z 3)) ∧
    (dvrDh M z 0 = -(z 1 * dvrDh M z 1 + z 2 * dvrDh M z 2 + z 3 * dvrDh M z 3)) ∧
    (dvrDq M z 0 = -(z 1 * dvrDq M z 1 + z 2 * dvrDq M z 2 + z 3 * dvrDq M z 3 + 2 * z 4)) ∧
    (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 0 2) * (3 * dvrEvR1 z (linChangeHom MR1 Q1_R1) ^ 2) +
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 0 3) * dvrEvR1 z (linChangeHom MR1 g2_R1) = 1) ∧
    (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 1 2) * (3 * dvrEvR1 z (linChangeHom MR1 Q1_R1) ^ 2) +
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 1 3) * dvrEvR1 z (linChangeHom MR1 g2_R1) = z 1 ^ 37)
  dvr_comp_rel_eul_chart1 : ∀ {B : Type} [CommRing B] [Algebra K B] [Algebra LGamma B] [IsScalarTower K LGamma B]
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z : Fin 5 → B) (_hz1 : z 1 = 1)
    (_hQ2 : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh : MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hz4 : z 4 = -MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))),
    let dt := KaehlerDifferential.D K B (algebraMap LGamma B tParamL)
    let ω : Fin 5 → KaehlerDifferential K B := fun s => KaehlerDifferential.D K B (z s)
    let MR1 := M.map (algebraMap K R1)
    (dvrDtQ M z • dt + dvrDQ M z 0 • ω 0 + dvrDQ M z 2 • ω 2 + dvrDQ M z 3 • ω 3 = 0) ∧
    (dvrDth M z • dt + dvrDh M z 0 • ω 0 + dvrDh M z 2 • ω 2 + dvrDh M z 3 • ω 3 = 0) ∧
    (ω 4 = -(dvrDtq M z • dt + dvrDq M z 0 • ω 0 + dvrDq M z 2 • ω 2 + dvrDq M z 3 • ω 3)) ∧
    (dvrDQ M z 1 = -(z 0 * dvrDQ M z 0 + z 2 * dvrDQ M z 2 + z 3 * dvrDQ M z 3)) ∧
    (dvrDh M z 1 = -(z 0 * dvrDh M z 0 + z 2 * dvrDh M z 2 + z 3 * dvrDh M z 3)) ∧
    (dvrDq M z 1 = -(z 0 * dvrDq M z 0 + z 2 * dvrDq M z 2 + z 3 * dvrDq M z 3 + 2 * z 4)) ∧
    (MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 1 2) * (3 * dvrEvR1 z (linChangeHom MR1 Q1_R1) ^ 2) +
      MvPolynomial.aeval (fun j : Fin 4 => z j.castSucc) (A' 1 3) * dvrEvR1 z (linChangeHom MR1 g2_R1) = 1)
  dvr_comp_hb0 : ∀ (M : Matrix (Fin 4) (Fin 4) K)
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
    (WL : Fin 32 → X.Opens) (U0L : X.Opens)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (hVr_G0 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 0))
    {B0L : Type} [CommRing B0L] [Algebra K B0L] [Algebra LGamma B0L] [IsScalarTower K LGamma B0L]
    (e0L : HodgeComputer.CechDeRham.Sec sX U0L ≃ₐ[K] B0L)
    (z0B0L : Fin 5 → B0L) (_hz0_0 : z0B0L 0 = 1)
    (_hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (_hR0_eq : dvrRVal M z0B0L = MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P4' * z0B0L 4)
    (hnc0_cube : z0B0L 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) H' = 0)
    (_hnc0_dt : dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDtQ M z0B0L +
      (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDth M z0B0L +
      (3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDtq M z0B0L = 0)
    (_hnc0_dH : ∀ k : Fin 4, MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (MvPolynomial.pderiv k H') =
      dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) g2_R1) * dvrDQ M z0B0L k.castSucc +
      (dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) A_R1) -
        dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) B_R1)) * dvrDh M z0B0L k.castSucc +
      (3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2) * dvrDq M z0B0L k.castSucc)
    (_hnc0_3z4 : 3 * z0B0L 4 ^ 2 = 3 * dvrEvR1 z0B0L (linChangeHom (M.map (algebraMap K R1)) Q1_R1) ^ 2)
    (_hpull0_secOf : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      HodgeComputer.CechDeRham.secPullback hιL hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf) =
        e0L.symm (evalCyclic H' z0B0L hnc0_cube f))
    (c23_0 c31_0 c12_0 : B0L)
    (_hunit_0 : c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
      c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
      c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1)
    (cL : HodgeComputer.CechDeRham.cechObj sX WL 2 1)
    (_hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιL (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2))),
    let b₀ : HodgeComputer.CechDeRham.cechObj sX (fun r => WL r ⊓ U0L) 2 0 := fun α =>
      let r := α 0
      let i := idxI (fin32Equiv r).2
      let hle : HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U0L) α ≤ U0L :=
        (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans inf_le_right
      let hleG : letI := CyclicGradRing.gradedRing hH'_hom
          HodgeComputer.CechDeRham.opensInter (fun r => WL r ⊓ U0L) α ≤
            ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (G_hom H' i * Z_hom H' 0) :=
        (HodgeComputer.CechDeRham.opensInter_le _ α 0).trans (hVr_G0 r)
      let res0 := HodgeComputer.CechDeRham.secRes sX hle
      let Ginv := HodgeComputer.CechDeRham.secPullback hιL hleG (GInvSec hH'_hom i 0 le_rfl)
      (-(res0 (e0L.symm (dvrRVal M z0B0L)) * Ginv * res0 (e0L.symm (dvrBVec M A' 0 z0B0L i)))) •
        HodgeComputer.CechDeRham.deRhamMap (res0.comp e0L.symm.toAlgHom) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0)
    HodgeComputer.CechDeRham.cechDiff sX (fun r => WL r ⊓ U0L) 2 0 b₀ =
      FptCech.cechRes sX (fun _ => inf_le_left) 2 1 cL

end FptGlobalOneForm


