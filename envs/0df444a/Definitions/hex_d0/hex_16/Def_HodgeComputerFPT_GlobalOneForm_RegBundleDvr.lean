-- Prove2me | Definitions.hex_d0.hex_16.Def_HodgeComputerFPT_GlobalOneForm_RegBundleDvr
-- name    : HodgeComputerFPT_GlobalOneForm_RegBundleDvr
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:58:15.766098+00:00
-- url     : https://prove2.me/theorems/d016595f-bacb-5108-b403-317860f84850
-- title:
--   HodgeComputer definitions: GlobalOneForm RegBundleDvr
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_RegBundleDvr` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_98.hex_56.Def_HodgeComputerFPT_GlobalOneForm_RegDefs

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

/-- Bundled Part 4B-2 Step 6a (per-component Scheja-Storch & GL₄-equivariance helpers). -/
structure RegDvrHelpersBundle : Prop where
  dvr_lift_etaL_comp : ∀ {D F : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F]
    [Algebra K D] [Algebra K F]
    [Algebra D LGamma] [Algebra D F] [Algebra LGamma F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [IsScalarTower K D LGamma] [IsScalarTower K LGamma F]
    [IsScalarTower LGamma LGamma[X] F] [IsScalarTower LGamma LGamma[T;T⁻¹] F]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F]
    [IsFractionRing D LGamma] [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [IsFractionRing LGamma[X] F] [IsFractionRing LGamma[T;T⁻¹] F]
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
    (_hFin_AF :
      let zF : F := algebraMap LGamma[X] F Polynomial.X
      let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
          ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
      let fF : Fin 2 → MvPolynomial (Fin 2) F :=
        ![dehomF (linChangeHom (M.map (algebraMap K LGamma)) Q2_L),
          dehomF (linChangeHom (M.map (algebraMap K LGamma)) h_L)]
      FiniteDimensional F (MvPolynomial (Fin 2) F ⧸ Ideal.span (Set.range fF)))
    (Jinv_AF :
      let zF : F := algebraMap LGamma[X] F Polynomial.X
      let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
          ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
      let fF : Fin 2 → MvPolynomial (Fin 2) F :=
        ![dehomF (linChangeHom (M.map (algebraMap K LGamma)) Q2_L),
          dehomF (linChangeHom (M.map (algebraMap K LGamma)) h_L)]
      MvPolynomial (Fin 2) F ⧸ Ideal.span (Set.range fF))
    (_hJinv_AF :
      let zF : F := algebraMap LGamma[X] F Polynomial.X
      let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
          ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
      let fF : Fin 2 → MvPolynomial (Fin 2) F :=
        ![dehomF (linChangeHom (M.map (algebraMap K LGamma)) Q2_L),
          dehomF (linChangeHom (M.map (algebraMap K LGamma)) h_L)]
      Jinv_AF * Ideal.Quotient.mk (Ideal.span (Set.range fF))
        (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (fF i)).det = 1),
    haveI : Algebra.FormallyEtale D LGamma :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
    let ML := M.map (algebraMap K LGamma)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
        ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
    let fF : Fin 2 → MvPolynomial (Fin 2) F := ![dehomF (linChangeHom ML Q2_L), dehomF (linChangeHom ML h_L)]
    let IA : Ideal (MvPolynomial (Fin 2) F) := Ideal.span (Set.range fF)
    let AF := MvPolynomial (Fin 2) F ⧸ IA
    let numPolyL : MvPolynomial (Fin 4) LGamma :=
      (A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) * linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1)
    let numAF : AF := Ideal.Quotient.mk IA (dehomF numPolyL)
    let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    ∀ 𝔪 : MaximalSpectrum AF,
      ∃ (ηD : KaehlerDifferential K D) (ωL : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2),
        deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηD) = FptCech.laurentRes bL ωL ∧
        HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωL =
          (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 *
            Algebra.trace F (AF ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal (numAF * Jinv_AF)))) •
            HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL)
  dvr_lift_etaL_gl_equiv : ∀ {D F : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F]
    [Algebra K D] [Algebra K F]
    [Algebra D LGamma] [Algebra LGamma F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [IsScalarTower K D LGamma] [IsScalarTower K LGamma F]
    [IsScalarTower LGamma LGamma[X] F] [IsScalarTower LGamma LGamma[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F]
    [IsFractionRing D LGamma] [IsFractionRing LGamma[X] F] [IsFractionRing LGamma[T;T⁻¹] F]
    (_hF_C : ∀ a : LGamma, algebraMap LGamma[T;T⁻¹] F (LaurentPolynomial.C a) = algebraMap LGamma F a)
    (_hF_T : algebraMap LGamma[T;T⁻¹] F (LaurentPolynomial.T (-37)) =
      (algebraMap LGamma[X] F Polynomial.X)⁻¹ ^ 37)
    (_hF_toL : ∀ p : Polynomial LGamma,
      algebraMap LGamma[T;T⁻¹] F (Polynomial.toLaurent p) = algebraMap LGamma[X] F p)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (M : Matrix (Fin 4) (Fin 4) K) (_hM : IsUnit M.det)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j))),
    haveI : Algebra.FormallyEtale D LGamma :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
    let ML := M.map (algebraMap K LGamma)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    ∀ (ηSum : KaehlerDifferential K D) (ωSum : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2)
      (resPoly : Polynomial LGamma),
      deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηSum) = FptCech.laurentRes bL ωSum →
      HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωSum =
        (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 * algebraMap LGamma[X] F resPoly)) •
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) →
      resPoly.coeff 36 = algRes 37 A' (linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1)) →
      ∃ ηD : KaehlerDifferential K D, KaehlerDifferential.map K K D LGamma ηD = etaL
  dvr_lift_etaL_finish : ∀ {D F : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F]
    [Algebra K D] [Algebra K F]
    [Algebra D LGamma] [Algebra LGamma F]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [IsScalarTower K D LGamma] [IsScalarTower K LGamma F]
    [IsScalarTower LGamma LGamma[X] F] [IsScalarTower LGamma LGamma[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F]
    [IsFractionRing D LGamma] [IsFractionRing LGamma[X] F] [IsFractionRing LGamma[T;T⁻¹] F]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (M : Matrix (Fin 4) (Fin 4) K)
    {m : ℕ} (_hm : 3 ≤ m)
    {H₂L H₃L B₂₀ B₂₁ B₃₀ B₃₁ : MvPolynomial (Fin 4) LGamma}
    (_hH₂L_hom : H₂L.IsHomogeneous m) (_hH₂L_no3 : ∀ e ∈ H₂L.support, e 3 = 0)
    (_hH₂L_mon : H₂L.coeff (Finsupp.single 2 m) = 1)
    (_hB₂₀_hom : B₂₀.IsHomogeneous (m - 2)) (_hB₂₁_hom : B₂₁.IsHomogeneous (m - 3))
    (_hH₂L_eq : H₂L = B₂₀ * linChangeHom (M.map (algebraMap K LGamma)) Q2_L +
      B₂₁ * linChangeHom (M.map (algebraMap K LGamma)) h_L)
    (_hH₃L_hom : H₃L.IsHomogeneous m) (_hH₃L_no2 : ∀ e ∈ H₃L.support, e 2 = 0)
    (_hH₃L_mon : H₃L.coeff (Finsupp.single 3 m) = 1)
    (_hB₃₀_hom : B₃₀.IsHomogeneous (m - 2)) (_hB₃₁_hom : B₃₁.IsHomogeneous (m - 3))
    (_hH₃L_eq : H₃L = B₃₀ * linChangeHom (M.map (algebraMap K LGamma)) Q2_L +
      B₃₁ * linChangeHom (M.map (algebraMap K LGamma)) h_L)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (_hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (_hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (Φ : MvPolynomial (Fin 4) LGamma) (_hΦ_hom : Φ.IsHomogeneous 9),
    haveI : Algebra.FormallyEtale D LGamma :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
    let ML := M.map (algebraMap K LGamma)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
        ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
    let p₂F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap LGamma F)) ![1, Polynomial.C zF, Polynomial.X, 0] H₂L
    let p₃F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap LGamma F)) ![1, Polynomial.C zF, 0, Polynomial.X] H₃L
    let fF : Fin 2 → MvPolynomial (Fin 2) F := ![dehomF (linChangeHom ML Q2_L), dehomF (linChangeHom ML h_L)]
    let UF : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F) :=
      Matrix.of ![![dehomF B₂₀, dehomF B₂₁], ![dehomF B₃₀, dehomF B₃₁]]
    let IA : Ideal (MvPolynomial (Fin 2) F) := Ideal.span (Set.range fF)
    let AF := MvPolynomial (Fin 2) F ⧸ IA
    let numPolyL : MvPolynomial (Fin 4) LGamma := (A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) * Φ
    let numAF : AF := Ideal.Quotient.mk IA (dehomF numPolyL)
    let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    (∀ i : Fin 2, ((![p₂F, p₃F] : Fin 2 → Polynomial F) i).Monic) →
    (∀ i : Fin 2, 0 < ((![p₂F, p₃F] : Fin 2 → Polynomial F) i).natDegree) →
    (∀ i : Fin 2, Polynomial.aeval (MvPolynomial.X i) ((![p₂F, p₃F] : Fin 2 → Polynomial F) i) =
      ∑ j : Fin 2, UF i j * fF j) →
    Finite (MaximalSpectrum AF) →
    (∀ (a : AF) [Fintype (MaximalSpectrum AF)], Algebra.trace F AF a =
      ∑ 𝔪 : MaximalSpectrum AF, Algebra.trace F (AF ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal a)) →
    ∀ (Jinv_AF : AF),
    (Jinv_AF * Ideal.Quotient.mk IA (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (fF i)).det = 1) →
    (∀ 𝔪 : MaximalSpectrum AF,
      ∃ (ηD : KaehlerDifferential K D) (ωL : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2),
        deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηD) = FptCech.laurentRes bL ωL ∧
        HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωL =
          (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 *
            Algebra.trace F (AF ⧸ 𝔪.asIdeal) (Ideal.Quotient.mk 𝔪.asIdeal (numAF * Jinv_AF)))) •
            HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL)) →
    ∃ (ηSum : KaehlerDifferential K D) (ωSum : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2)
      (resPoly : Polynomial LGamma),
      deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηSum) = FptCech.laurentRes bL ωSum ∧
      HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωSum =
        (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 * algebraMap LGamma[X] F resPoly)) •
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) ∧
      resPoly.coeff 36 = algRes 37 A' Φ

end FptGlobalOneForm


