-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_comp
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:00:45.936644+00:00
-- url     : https://prove2.me/submissions/97bcf906-ddfc-4aaf-ae01-6e5246fb3bbe

import Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
import Definitions.hex_d0.hex_8d.Def_HodgeComputerFPT_GlobalOneForm_RegBundleComp
import Theorems.hex_4a.hex_7d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_chart0
import Theorems.hex_17.hex_7e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_geom
import Theorems.hex_5d.hex_98.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_lift_trace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegCompProof

private abbrev dvr_comp_integrality := @RegChart0Bundle.dvr_comp_integrality HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart0

private abbrev exists_dvr_oneForm_component_geom := @RegGeomBundle.exists_dvr_oneForm_component_geom HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_geom

private abbrev dvr_comp_lift_and_trace := @RegLiftTraceBundle.dvr_comp_lift_and_trace HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_lift_trace

private theorem exists_dvr_oneForm_component_finish
    {D F M_fld : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field F] [Field M_fld] [CharZero F]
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
    [IsFractionRing D LGamma] [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    [IsFractionRing LGamma[X] F] [IsFractionRing LGamma[T;T⁻¹] F]
    [FiniteDimensional F M_fld]
    (hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ϖ : D) (hϖ : Irreducible ϖ)
    {m : ℕ} (W : Fin m → (integralP1GlueData K D M_fld).scheme.Opens) (hWaff : ∀ i, IsAffineOpen (W i))
    (hWcov : ⨆ i : Fin m, W i = ⊤)
    (cX : HodgeComputer.CechDeRham.cechObj (integralP1GlueData K D M_fld).sX W 2 1)
    (hcX : HodgeComputer.CechDeRham.cechDiff (integralP1GlueData K D M_fld).sX W 2 1 cX = 0)
    (L_lift : FptCech.TwoOpenLift
      (integralP1J K D M_fld ϖ ≫ (integralP1GlueData K D M_fld).sX)
      (integralP1J K D M_fld ϖ ⁻¹ᵁ (integralP1GlueData K D M_fld).U₀)
      (integralP1J K D M_fld ϖ ⁻¹ᵁ (integralP1GlueData K D M_fld).U₁)
      (fun i => integralP1J K D M_fld ϖ ⁻¹ᵁ W i) 2
      (FptCech.cechPullback (f := integralP1J K D M_fld ϖ)
        (sX' := integralP1J K D M_fld ϖ ≫ (integralP1GlueData K D M_fld).sX)
        (sX := (integralP1GlueData K D M_fld).sX)
        (V := fun i => integralP1J K D M_fld ϖ ⁻¹ᵁ W i) (W := W)
        rfl (fun _ => le_refl _) 2 1 cX))
    (rhs : HodgeComputer.CechDeRham.deRhamModule K F 2)
    (htrace : FptCech.deRhamTrace K F M_fld 2
      (HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K ↥(integralClosure LGamma[T;T⁻¹] M_fld) M_fld) 2
        (HodgeComputer.CechDeRham.deRhamMap ((integralP1OverlapEquivL (M := M_fld) hLF ϖ hϖ).toAlgHom.comp
          (HodgeComputer.CechDeRham.secRes _ (fun _ hx => hx))) 2 L_lift.θ₀inf)) = rhs) :
    haveI : Algebra.FormallyEtale D LGamma :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
    let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
    ∃ (ηD : KaehlerDifferential K D) (ωL : HodgeComputer.CechDeRham.deRhamModule K LGamma[T;T⁻¹] 2),
      deRham1OfKaehler (KaehlerDifferential.map K K D LGamma ηD) = FptCech.laurentRes bL ωL ∧
      HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 ωL = rhs := by
  have : Algebra.FormallyEtale D LGamma :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
  let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
  obtain ⟨ηD, hηD⟩ := exists_dvr_oneForm_of_integralP1_cover (K := K) (D := D) (L := LGamma)
    (F := F) (M := M_fld) hLF bD ϖ hϖ W hWaff hWcov cX hcX L_lift
  let θ_B01L := HodgeComputer.CechDeRham.deRhamMap ((integralP1OverlapEquivL (M := M_fld) hLF ϖ hϖ).toAlgHom.comp
    (HodgeComputer.CechDeRham.secRes _ (fun _ hx => hx))) 2 L_lift.θ₀inf
  let ωL := Classical.choose (FptCech.trace_twoForm_regular_laurent (K := K) (D := LGamma)
    (F := F) (M := M_fld) bL ↥(integralClosure LGamma[T;T⁻¹] M_fld) θ_B01L)
  have hωL_spec := Classical.choose_spec (FptCech.trace_twoForm_regular_laurent (K := K) (D := LGamma)
    (F := F) (M := M_fld) bL ↥(integralClosure LGamma[T;T⁻¹] M_fld) θ_B01L)
  exact ⟨ηD, ωL, hηD.trans (FptCech.laurentTraceRes_spec (K := K) (D := LGamma) (F := F) (M := M_fld)
    bL ↥(integralClosure LGamma[T;T⁻¹] M_fld) θ_B01L ωL hωL_spec), hωL_spec.trans htrace⟩

/-- Concrete `integralClosure`/`P1InfSubalg` bridge feeding `dvr_comp_lift_and_trace`
(no `D`/`D[X]`/`integralP1GlueData` typeclass instances in scope). -/
private theorem exists_dvr_oneForm_component_bridge
    {XL : Scheme} {sXL : XL ⟶ Spec (CommRingCat.of K)}
    {F M_fld : Type} [Field F] [Field M_fld] [CharZero F]
    [Algebra K F] [Algebra K M_fld]
    [Algebra LGamma F] [Algebra LGamma M_fld]
    [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra F M_fld] [Algebra LGamma[X] M_fld] [Algebra LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K LGamma F] [IsScalarTower K LGamma M_fld]
    [IsScalarTower LGamma F M_fld] [IsScalarTower LGamma LGamma[X] F]
    [IsScalarTower LGamma LGamma[X] M_fld] [IsScalarTower LGamma LGamma[T;T⁻¹] M_fld]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F]
    [IsScalarTower K F M_fld] [IsScalarTower K LGamma[X] M_fld] [IsScalarTower K LGamma[T;T⁻¹] M_fld]
    [IsScalarTower LGamma[X] F M_fld] [IsScalarTower LGamma[T;T⁻¹] F M_fld]
    [IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld]
    [FiniteDimensional F M_fld]
    (bL : Module.Basis (Fin 1) LGamma (KaehlerDifferential K LGamma))
    (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det)
    {H' P4' : MvPolynomial (Fin 4) K}
    (hH'_hom : H'.IsHomogeneous 6) (hP4'_hom : P4'.IsHomogeneous 4)
    (hH'_sm : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈ Ideal.span (Set.range fun j : Fin 4 =>
      MvPolynomial.pderiv j H'))
    (hH'_eq : H' = linChangeHom M FptSymbols.genericH)
    (hP4'_eq : P4' = linChangeHom M (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2))
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (ιL : XL ⟶ THScheme hH'_hom) (hιLs : ιL ≫ sTH hH'_hom = sXL)
    (WL : Fin 32 → XL.Opens) (U0L U1L U01L : XL.Opens)
    (h01_le : U01L ≤ U0L ⊓ U1L) (h01_ge : U0L ⊓ U1L ≤ U01L)
    (hWL_cov : ∀ r : Fin 32, WL r ≤ ιL ⁻¹ᵁ (cov16 hH'_hom isUnit_six_K hH'_sm).open_ (fin32Equiv r).2)
    (hU0L_Z0 : letI := CyclicGradRing.gradedRing hH'_hom
      U0L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 0))
    (hU1L_Z1 : letI := CyclicGradRing.gradedRing hH'_hom
      U1L ≤ ιL ⁻¹ᵁ Proj.basicOpen (CyclicGradRing.grade K H') (Z_hom H' 1))
    (e0L : HodgeComputer.CechDeRham.Sec sXL U0L ≃ₐ[K] ↥(integralClosure LGamma[X] M_fld))
    (e1L : HodgeComputer.CechDeRham.Sec sXL U1L ≃ₐ[K] ↥(P1InfSubalg K LGamma M_fld))
    (e01L_nat : HodgeComputer.CechDeRham.Sec sXL U01L ≃ₐ[K] ↥(integralClosure LGamma[T;T⁻¹] M_fld))
    (he01_left_val : ∀ x : ↥(integralClosure LGamma[X] M_fld),
      (e01L_nat (HodgeComputer.CechDeRham.secRes sXL (h01_le.trans inf_le_left) (e0L.symm x))).1 = x.1)
    (he01_right_val : ∀ x : ↥(P1InfSubalg K LGamma M_fld),
      (e01L_nat (HodgeComputer.CechDeRham.secRes sXL (h01_le.trans inf_le_right) (e1L.symm x))).1 = x.1)
    (u₂ u₃ Jinv : M_fld)
    (hTM_ne : algebraMap LGamma[X] M_fld Polynomial.X ≠ 0)
    (z0M z1M : Fin 5 → M_fld)
    (hz0M : z0M = ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃,
      -MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
        (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1))])
    (hz1M : z1M = ![(algebraMap LGamma[X] M_fld Polynomial.X)⁻¹, 1,
      (algebraMap LGamma[X] M_fld Polynomial.X)⁻¹ * u₂,
      (algebraMap LGamma[X] M_fld Polynomial.X)⁻¹ * u₃,
      (algebraMap LGamma[X] M_fld Polynomial.X)⁻¹ ^ 2 * z0M 4])
    (hint_z0L : ∀ s : Fin 5, z0M s ∈ integralClosure LGamma[X] M_fld)
    (hint_z1L : ∀ s : Fin 5, z1M s ∈ P1InfSubalg K LGamma M_fld)
    (hQ2_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz0M_cube : z0M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z0M j.castSucc) H' = 0)
    (hz1M_cube : z1M 4 ^ 3 + MvPolynomial.aeval (fun j : Fin 4 => z1M j.castSucc) H' = 0)
    (hpull0_val : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      (e0L (HodgeComputer.CechDeRham.secPullback hιLs hU0L_Z0 (secOf hH'_hom 0 le_rfl f hf))).1 =
        evalCyclic H' z0M hz0M_cube f)
    (hpull1_val : ∀ {d : ℕ} (f : CyclicGradRing K H') (hf : f ∈ CyclicGradRing.grade K H' d),
      (e1L (HodgeComputer.CechDeRham.secPullback hιLs hU1L_Z1 (secOf hH'_hom 1 le_rfl f hf))).1 =
        evalCyclic H' z1M hz1M_cube f)
    (cL : HodgeComputer.CechDeRham.cechObj sXL WL 2 1)
    (hcL : ∀ α : Fin 2 → Fin 32,
      cL α = HodgeComputer.CechDeRham.deRhamMap
        (HodgeComputer.CechDeRham.secPullback hιLs (fun _ hx => (HodgeComputer.CechDeRham.mem_opensInter _ _ _).mpr fun m =>
          hWL_cov (α m) (HodgeComputer.CechDeRham.opensInter_le _ α m hx))) 2
        (omegaR_cochain hH'_hom hP4'_hom isUnit_six_K hH'_sm 2 1 ⟨rfl⟩ (fun m => (fin32Equiv (α m)).2)))
    (hJinv_M : Jinv *
      (MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) h_L)) -
       MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) h_L))) = 1) :
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let ML := M.map (algebraMap K LGamma)
    ∃ L_lift : FptCech.TwoOpenLift sXL U0L U1L WL 2 cL,
      FptCech.deRhamTrace K F M_fld 2
        (HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K ↥(integralClosure LGamma[T;T⁻¹] M_fld) M_fld) 2
          (HodgeComputer.CechDeRham.deRhamMap (e01L_nat.toAlgHom.comp (HodgeComputer.CechDeRham.secRes sXL h01_le)) 2 L_lift.θ₀inf)) =
        (-(algebraMap LGamma F (bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)) * zF⁻¹ ^ 37 *
          Algebra.trace F M_fld (MvPolynomial.aeval ![1, algebraMap F M_fld zF, u₂, u₃]
            ((A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) *
              linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1)) * Jinv))) •
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) := by
  intro zF ML
  let B0L := ↥(integralClosure LGamma[X] M_fld)
  let B1L := ↥(P1InfSubalg K LGamma M_fld)
  let B01L := ↥(integralClosure LGamma[T;T⁻¹] M_fld)
  let : Algebra LGamma B0L := ((algebraMap LGamma[X] B0L).comp Polynomial.C).toAlgebra
  have : IsScalarTower K LGamma B0L := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change (algebraMap K B0L c).1 = algebraMap LGamma[X] M_fld (Polynomial.C (algebraMap K LGamma c))
    rw [IsScalarTower.algebraMap_apply K LGamma[X] B0L, Subalgebra.coe_algebraMap,
      ← IsScalarTower.algebraMap_apply K LGamma[X] M_fld, Polynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply LGamma LGamma[X] M_fld,
      ← IsScalarTower.algebraMap_apply K LGamma M_fld])
  let : Algebra LGamma B1L :=
    ({ toFun := fun a => ⟨algebraMap LGamma M_fld a, by
          let : Algebra LGamma[X] M_fld := (invPolyToM K LGamma M_fld).toRingHom.toAlgebra
          have heq : algebraMap LGamma M_fld a = invPolyToM K LGamma M_fld (Polynomial.C a) := by
            rw [invPolyToM, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', FptCech.toLaurentInvAlgHom_C,
              LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply LGamma LGamma[T;T⁻¹] M_fld]
          rw [heq]; exact isIntegral_algebraMap⟩
       map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _),
       map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) } :
      LGamma →+* B1L).toAlgebra
  have : IsScalarTower K LGamma B1L := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change algebraMap K M_fld c = algebraMap LGamma M_fld (algebraMap K LGamma c)
    exact IsScalarTower.algebraMap_apply K LGamma M_fld c)
  let : Algebra LGamma B01L := ((algebraMap LGamma[T;T⁻¹] B01L).comp LaurentPolynomial.C).toAlgebra
  have : IsScalarTower K LGamma B01L := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change (algebraMap K B01L c).1 = algebraMap LGamma[T;T⁻¹] M_fld (LaurentPolynomial.C (algebraMap K LGamma c))
    rw [IsScalarTower.algebraMap_apply K LGamma[T;T⁻¹] B01L, Subalgebra.coe_algebraMap,
      ← IsScalarTower.algebraMap_apply K LGamma[T;T⁻¹] M_fld, LaurentPolynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply LGamma LGamma[T;T⁻¹] M_fld,
      ← IsScalarTower.algebraMap_apply K LGamma M_fld])
  let z0B0L : Fin 5 → B0L := fun s => ⟨z0M s, hint_z0L s⟩
  let z1B1L : Fin 5 → B1L := fun s => ⟨z1M s, hint_z1L s⟩
  let valB0L : B0L →ₐ[LGamma] M_fld :=
    { __ := (integralClosure LGamma[X] M_fld).val.toRingHom
      commutes' := fun a => by
        change algebraMap LGamma[X] M_fld (Polynomial.C a) = algebraMap LGamma M_fld a
        rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply LGamma LGamma[X] M_fld] }
  let valB1L : B1L →ₐ[LGamma] M_fld :=
    { __ := (P1InfSubalg K LGamma M_fld).val.toRingHom
      commutes' := fun _ => rfl }
  let valB01L : B01L →ₐ[LGamma] M_fld :=
    { __ := (integralClosure LGamma[T;T⁻¹] M_fld).val.toRingHom
      commutes' := fun a => by
        change algebraMap LGamma[T;T⁻¹] M_fld (LaurentPolynomial.C a) = algebraMap LGamma M_fld a
        rw [LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply LGamma LGamma[T;T⁻¹] M_fld] }
  let inc0_01 : B0L →ₐ[K] B01L :=
    { toFun := fun x => ⟨x.1, x.2.tower_top (R := LGamma[X])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        change (algebraMap K B0L c).1 = (algebraMap K B01L c).1
        rw [IsScalarTower.algebraMap_apply K LGamma[X] B0L, Subalgebra.coe_algebraMap,
          ← IsScalarTower.algebraMap_apply K LGamma[X] M_fld,
          IsScalarTower.algebraMap_apply K LGamma[T;T⁻¹] B01L, Subalgebra.coe_algebraMap,
          ← IsScalarTower.algebraMap_apply K LGamma[T;T⁻¹] M_fld]) }
  let inc1_01 : B1L →ₐ[K] B01L :=
    { toFun := fun x => ⟨x.1, by
        let : Algebra LGamma[X] LGamma[T;T⁻¹] := (FptCech.toLaurentInvAlgHom K LGamma).toRingHom.toAlgebra
        let : Algebra LGamma[X] M_fld := (invPolyToM K LGamma M_fld).toRingHom.toAlgebra
        have : IsScalarTower LGamma[X] LGamma[T;T⁻¹] M_fld := IsScalarTower.of_algebraMap_eq fun _ => rfl
        exact x.2.tower_top (R := LGamma[X])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        change algebraMap K M_fld c = (algebraMap K B01L c).1
        rw [IsScalarTower.algebraMap_apply K LGamma[T;T⁻¹] B01L, Subalgebra.coe_algebraMap,
          ← IsScalarTower.algebraMap_apply K LGamma[T;T⁻¹] M_fld]) }
  have hdt_eq : inc1_01 (algebraMap LGamma B1L tParamL) = inc0_01 (algebraMap LGamma B0L tParamL) :=
    Subtype.ext (by
      change algebraMap LGamma M_fld tParamL = algebraMap LGamma[X] M_fld (Polynomial.C tParamL)
      rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply LGamma LGamma[X] M_fld])
  have hres := dvr_comp_lift_and_trace (F := F) (M_fld := M_fld) (B0L := B0L) (B1L := B1L) (B01L := B01L)
    bL M hM hH'_hom hP4'_hom hH'_sm hH'_eq hP4'_eq A' hA'_hom hA'_eq
    ιL hιLs WL U0L U1L U01L h01_le h01_ge hWL_cov hU0L_Z0 hU1L_Z1 e0L e1L e01L_nat inc0_01 inc1_01
    valB0L valB1L valB01L (fun _ _ h => Subtype.ext h) (fun _ _ h => Subtype.ext h) (fun _ _ h => Subtype.ext h)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x => Subtype.ext (he01_left_val x)) (fun x => Subtype.ext (he01_right_val x))
    u₂ u₃ Jinv hTM_ne z0M z1M hz0M hz1M z0B0L z1B1L
    (fun _ => rfl) (fun _ => rfl) hQ2_M hh_M hz0M_cube hz1M_cube hpull0_val hpull1_val hdt_eq
    cL hcL hJinv_M
  exact hres

/-- Per-component DVR 1-form lift for any finite field extension `M_fld / F` carrying a point
`(1, T, u₂, u₃)` of `C'_L` with invertible affine Jacobian `J₂₃`. -/
private theorem exists_dvr_oneForm_component
    {D F M_fld : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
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
    (hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ϖ : D) (hϖ : Irreducible ϖ)
    (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det)
    {m : ℕ} (_hm : 3 ≤ m)
    {H₂D H₃D : MvPolynomial (Fin 4) D}
    (hH₂_mem : MvPolynomial.map (algebraMap D LGamma) H₂D ∈
      Ideal.span ({linChangeHom (M.map (algebraMap K LGamma)) Q2_L,
        linChangeHom (M.map (algebraMap K LGamma)) h_L} : Set (MvPolynomial (Fin 4) LGamma)))
    (hH₂_hom : H₂D.IsHomogeneous m) (hH₂_no3 : ∀ e ∈ H₂D.support, e 3 = 0)
    (hH₂_mon : H₂D.coeff (Finsupp.single 2 m) = 1)
    (hH₃_mem : MvPolynomial.map (algebraMap D LGamma) H₃D ∈
      Ideal.span ({linChangeHom (M.map (algebraMap K LGamma)) Q2_L,
        linChangeHom (M.map (algebraMap K LGamma)) h_L} : Set (MvPolynomial (Fin 4) LGamma)))
    (hH₃_hom : H₃D.IsHomogeneous m) (hH₃_no2 : ∀ e ∈ H₃D.support, e 2 = 0)
    (hH₃_mon : H₃D.coeff (Finsupp.single 3 m) = 1)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_hom : ∀ i j : Fin 4, (A' i j).IsHomogeneous (37 - degs_Art j))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (u₂ u₃ Jinv : M_fld)
    (hQ2_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_M : MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
      (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hJinv_M : Jinv *
      (MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) h_L)) -
       MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) h_L))) = 1) :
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
          HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) := by
  have : Algebra.FormallyEtale D LGamma :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let zF : F := algebraMap LGamma[X] F Polynomial.X
  let TM : M_fld := algebraMap LGamma[X] M_fld Polynomial.X
  have hTM_eq : TM = algebraMap F M_fld zF := IsScalarTower.algebraMap_apply LGamma[X] F M_fld Polynomial.X
  have hzF_ne : zF ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero (IsFractionRing.injective LGamma[X] F (h0.trans (map_zero _).symm))
  have hTM_ne : TM ≠ 0 := by rw [hTM_eq]; exact fun h0 => hzF_ne ((algebraMap F M_fld).injective (h0.trans (map_zero _).symm))
  let SM : M_fld := TM⁻¹
  have hTS_M : TM * SM = 1 := mul_inv_cancel₀ hTM_ne
  let ML := M.map (algebraMap K LGamma)
  let Q1' := linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)
  let z0M : Fin 5 → M_fld := ![1, TM, u₂, u₃, -MvPolynomial.aeval ![1, TM, u₂, u₃] Q1']
  let z1M : Fin 5 → M_fld := ![SM, 1, SM * u₂, SM * u₃, SM ^ 2 * z0M 4]
  have hLM := integralP1_hLM (K := K) (D := D) (L := LGamma) (F := F) (M := M_fld) hLF
  have hDL := integralP1_hDL (K := K) (D := D) (L := LGamma) (M := M_fld) hLM
  have hDL_inf := integralP1_hDL_inf (K := K) (D := D) (L := LGamma) (M := M_fld) hLM
  have hTM_DX : TM = algebraMap D[X] M_fld Polynomial.X := by rw [← hDL Polynomial.X, Polynomial.map_X]
  have hScale_M : ∀ s : Fin 5, z0M s = (algebraMap D[X] M_fld Polynomial.X) ^ wt5 s * z1M s := fun s => by
    rw [← hTM_DX]
    fin_cases s
    · change (1 : M_fld) = TM ^ 1 * SM; rw [pow_one, hTS_M]
    · change TM = TM ^ 1 * 1; simp
    · change u₂ = TM ^ 1 * (SM * u₂); rw [pow_one, ← mul_assoc, hTS_M, one_mul]
    · change u₃ = TM ^ 1 * (SM * u₃); rw [pow_one, ← mul_assoc, hTS_M, one_mul]
    · change z0M 4 = TM ^ 2 * (SM ^ 2 * z0M 4); rw [← mul_assoc, ← mul_pow, hTS_M, one_pow, one_mul]
  obtain ⟨hint_z0, hint_z1, hz0M_cube0, hz1M_cube0⟩ :=
    dvr_comp_integrality hDL hDL_inf M hH₂_mem hH₂_hom hH₂_no3 hH₂_mon hH₃_mem hH₃_hom hH₃_no2 hH₃_mon
      u₂ u₃ hTM_ne hQ2_M hh_M
  let H' := linChangeHom M FptSymbols.genericH
  let P4' := linChangeHom M (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2)
  have hH'_hom : H'.IsHomogeneous 6 := isHomogeneous_linChangeHom M genericH_isHomogeneous
  have hP4'_hom : P4'.IsHomogeneous 4 := isHomogeneous_linChangeHom M (by
    simpa using ((MvPolynomial.isHomogeneous_X K 0).pow 3).mul (MvPolynomial.isHomogeneous_X K 2))
  have hH'_sm := smooth_linChange_H M hM
  obtain ⟨W, cX, ι, hιs, hWL_cov, hU0L_Z0, hU1L_Z1, hWaff, hWcov, hcX,
      hint_z0L, hint_z1L, he01_left_val, he01_right_val, hpull0_val, hpull1_val, hcL⟩ :=
    exists_dvr_oneForm_component_geom hLF ϖ hϖ H' P4' hH'_hom hP4'_hom hH'_sm
      z0M z1M rfl rfl hScale_M hint_z0 hint_z1 hz0M_cube0 hz1M_cube0
  let G := integralP1GlueData K D M_fld
  let j := integralP1J K D M_fld ϖ
  let bL := FptCech.baseChangeKaehlerBasis (L := LGamma) bD
  obtain ⟨L_lift, htrace⟩ :=
    exists_dvr_oneForm_component_bridge (F := F) bL M hM hH'_hom hP4'_hom hH'_sm rfl rfl A' hA'_hom hA'_eq
      (j ≫ ι) (by rw [Category.assoc, hιs]) (fun r => j ⁻¹ᵁ W r) (j ⁻¹ᵁ G.U₀) (j ⁻¹ᵁ G.U₁) (j ⁻¹ᵁ (G.U₀ ⊓ G.U₁))
      (fun _ hx => hx) (fun _ hx => hx) hWL_cov hU0L_Z0 hU1L_Z1
      (integralP1Equiv0L hLF ϖ hϖ) (integralP1Equiv1L hLF ϖ hϖ) (integralP1OverlapEquivL (M := M_fld) hLF ϖ hϖ)
      he01_left_val he01_right_val u₂ u₃ Jinv hTM_ne z0M z1M rfl rfl hint_z0L hint_z1L
      hQ2_M hh_M hz0M_cube0 hz1M_cube0 hpull0_val hpull1_val
      (FptCech.cechPullback (f := j) (sX' := j ≫ G.sX) (sX := G.sX)
        (V := fun r => j ⁻¹ᵁ W r) (W := W) rfl (fun _ => le_refl _) 2 1 cX)
      hcL hJinv_M
  exact exists_dvr_oneForm_component_finish hLF bD ϖ hϖ W hWaff hWcov cX hcX L_lift _ htrace

private theorem regCompBundle_proof : RegCompBundle where
  exists_dvr_oneForm_component := @exists_dvr_oneForm_component

end RegCompProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegCompBundle :=
  FptGlobalOneForm.regCompBundle_proof
