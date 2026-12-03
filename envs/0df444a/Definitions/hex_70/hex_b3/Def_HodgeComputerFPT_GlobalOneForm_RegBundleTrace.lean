-- Prove2me | Definitions.hex_70.hex_b3.Def_HodgeComputerFPT_GlobalOneForm_RegBundleTrace
-- name    : HodgeComputerFPT_GlobalOneForm_RegBundleTrace
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:49:46.864152+00:00
-- url     : https://prove2.me/theorems/70b35c53-1548-5ec5-b436-7abb11362830
-- title:
--   HodgeComputer definitions: GlobalOneForm RegBundleTrace
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_RegBundleTrace` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_98.hex_56.Def_HodgeComputerFPT_GlobalOneForm_RegDefs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

/-- Bundled Part 4B-2 Step 3a (overlap coboundary `θ₀∞`). -/
structure RegHThetaBundle : Prop where
  dvr_comp_htheta : ∀ (M : Matrix (Fin 4) (Fin 4) K)
    {H' P4' : MvPolynomial (Fin 4) K}
    {hH'_hom : H'.IsHomogeneous 6} {_hP4'_hom : P4'.IsHomogeneous 4}
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (_hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of K)}
    (ιL : X ⟶ THScheme hH'_hom) (hιL : ιL ≫ sTH hH'_hom = sX)
    (WL : Fin 32 → X.Opens) (U0L U1L : X.Opens)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (hVr_G0 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 0))
    (hVr_G1 : ∀ r : Fin 32, letI := CyclicGradRing.gradedRing hH'_hom
      WL r ⊓ U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H')
        (G_hom H' (idxI (fin32Equiv r).2) * Z_hom H' 1))
    {B0L B1L B01L : Type} [CommRing B0L] [CommRing B1L] [CommRing B01L]
    [Algebra K B0L] [Algebra K B1L] [Algebra K B01L]
    [Algebra LGamma B0L] [Algebra LGamma B1L] [Algebra LGamma B01L]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B1L] [IsScalarTower K LGamma B01L]
    (e0L : HodgeComputer.CechDeRham.Sec sX U0L ≃ₐ[K] B0L)
    (e1L : HodgeComputer.CechDeRham.Sec sX U1L ≃ₐ[K] B1L)
    (e01L : HodgeComputer.CechDeRham.Sec sX (U0L ⊓ U1L) ≃ₐ[K] B01L)
    (inc0_01 : B0L →ₐ[K] B01L) (inc1_01 : B1L →ₐ[K] B01L)
    (_he01_left : ∀ x : B0L, e01L (HodgeComputer.CechDeRham.secRes sX inf_le_left (e0L.symm x)) = inc0_01 x)
    (_he01_right : ∀ x : B1L, e01L (HodgeComputer.CechDeRham.secRes sX inf_le_right (e1L.symm x)) = inc1_01 x)
    (z0B0L : Fin 5 → B0L) (z1B1L : Fin 5 → B1L)
    (_hz0_0 : z0B0L 0 = 1)
    (_hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (_hR0_eq : dvrRVal M z0B0L = MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P4' * z0B0L 4)
    (_hR1_eq : dvrRVal M z1B1L = MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P4' * z1B1L 4)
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
    (c23_0 c31_0 c12_0 : B0L) (c23_1 c30_1 c02_1 : B1L)
    (_hTS_01 : inc0_01 (z0B0L 1) * inc1_01 (z1B1L 0) = 1)
    (_hz4_sc : inc1_01 (z1B1L 4) = inc1_01 (z1B1L 0) ^ 2 * inc0_01 (z0B0L 4))
    (_hscale_01 : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) LGamma}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (_hscale_01_K : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) K}, P.IsHomogeneous d →
      inc1_01 (MvPolynomial.aeval (fun j : Fin 4 => z1B1L j.castSucc) P) =
        inc1_01 (z1B1L 0) ^ d * inc0_01 (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P))
    (_hμ1_eq_01 : HodgeComputer.CechDeRham.deRhamMap inc1_01 2 (dvrMu1 z1B1L c23_1 c30_1 c02_1) =
      -(inc0_01 (z0B0L 1) • HodgeComputer.CechDeRham.deRhamMap inc0_01 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0))),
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
    let A02_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 2)
    let A03_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 3)
    let A12_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 2)
    let A13_B0L := MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 3)
    let θ_coeff_B01L : B01L :=
      inc1_01 (z1B1L 0) ^ 37 * inc0_01 ((A02_B0L * A13_B0L - A03_B0L * A12_B0L) * dvrRVal M z0B0L * dvrDth M z0B0L)
    let θ₀inf : HodgeComputer.CechDeRham.deRhamSec sX (U0L ⊓ U1L) 2 :=
      (e01L.symm θ_coeff_B01L) •
        HodgeComputer.CechDeRham.deRhamMap ((HodgeComputer.CechDeRham.secRes sX inf_le_left).comp e0L.symm.toAlgHom) 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0)
    HodgeComputer.CechDeRham.cechAug sX (fun r => WL r ⊓ (U0L ⊓ U1L)) (U0L ⊓ U1L) (fun _ => inf_le_right) 2 θ₀inf =
      FptCech.cechRes sX (fun _ => inf_le_inf_left _ inf_le_left) 2 0 b₀ -
      FptCech.cechRes sX (fun _ => inf_le_inf_left _ inf_le_right) 2 0 binf

/-- Bundled Part 4B-2 Step 3b (Laurent trace evaluation). -/
structure RegTraceBundle : Prop where
  dvr_comp_trace : ∀ {F M_fld B0L B01L : Type} [Field F] [Field M_fld] [CharZero F]
    [CommRing B0L] [CommRing B01L]
    [Algebra K F] [Algebra K M_fld] [Algebra K B0L] [Algebra K B01L]
    [Algebra LGamma F] [Algebra LGamma M_fld] [Algebra LGamma B0L] [Algebra LGamma B01L]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra F M_fld] [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [Algebra B01L M_fld]
    [IsScalarTower K LGamma F] [IsScalarTower K LGamma M_fld]
    [IsScalarTower K LGamma B0L] [IsScalarTower K LGamma B01L]
    [IsScalarTower LGamma F M_fld] [IsScalarTower LGamma LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K F M_fld] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower LGamma[X] F M_fld] [IsScalarTower LGamma[T;T⁻¹] F M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K B01L M_fld]
    [FiniteDimensional F M_fld]
    (bL : Module.Basis (Fin 1) LGamma (KaehlerDifferential K LGamma))
    (inc0_01 : B0L →ₐ[K] B01L) (valB0L : B0L →ₐ[LGamma] M_fld)
    (_hval : ∀ x : B0L, algebraMap B01L M_fld (inc0_01 x) = valB0L x)
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z0B0L : Fin 5 → B0L) (_hz0_0 : z0B0L 0 = 1)
    (_hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (_hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (_hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (c23_0 c31_0 c12_0 : B0L)
    (_hunit_0 : c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
      c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
      c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1)
    (u₂ u₃ Jinv : M_fld)
    (S_B01L : B01L)
    (_hS_M : algebraMap B01L M_fld S_B01L = (algebraMap F M_fld (algebraMap LGamma[X] F Polynomial.X))⁻¹)
    (_hz0_base : (fun j : Fin 4 => valB0L (z0B0L j.castSucc)) =
      ![1, algebraMap F M_fld (algebraMap LGamma[X] F Polynomial.X), u₂, u₃])
    (_hz4_val : valB0L (z0B0L 4) =
      -MvPolynomial.aeval ![1, algebraMap F M_fld (algebraMap LGamma[X] F Polynomial.X), u₂, u₃]
        (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (_hJinv_M : Jinv *
      (MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) h_L)) -
       MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) h_L))) = 1)
    (θ_B01L : HodgeComputer.CechDeRham.deRhamModule K B01L 2)
    (_hθ_B01L_eq : θ_B01L =
      dvrDeRhamSmul (S_B01L ^ 37 * inc0_01 ((MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 2) *
          MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 3) -
        MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 3) *
          MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 2)) *
        dvrRVal M z0B0L * dvrDth M z0B0L))
        (HodgeComputer.CechDeRham.deRhamMap inc0_01 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0))),
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let vM : Fin 4 → M_fld := ![1, algebraMap F M_fld zF, u₂, u₃]
    let ML := M.map (algebraMap K LGamma)
    let numM : M_fld :=
      MvPolynomial.aeval vM ((A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) *
        linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1))
    FptCech.deRhamTrace K F M_fld 2 (HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K B01L M_fld) 2 θ_B01L) =
      (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 * Algebra.trace F M_fld (numM * Jinv))) •
        HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL)

end FptGlobalOneForm


