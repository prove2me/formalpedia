-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_trace
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:57:40.837397+00:00
-- url     : https://prove2.me/submissions/88da4792-7cff-4142-a4ae-1f0ab48ed1aa

import Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
import Definitions.hex_70.hex_b3.Def_HodgeComputerFPT_GlobalOneForm_RegBundleTrace
import Theorems.hex_4a.hex_7d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_chart0

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegTraceProof

private abbrev dvr_comp_rel_eul_chart0 := @RegChart0Bundle.dvr_comp_rel_eul_chart0 HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_chart0

private lemma dvr_comp_trace_mu0
    {F M_fld B0L B01L : Type} [Field F] [Field M_fld] [CharZero F]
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
    (bL : Module.Basis (Fin 1) LGamma (KaehlerDifferential K LGamma))
    (inc0_01 : B0L →ₐ[K] B01L) (valB0L : B0L →ₐ[LGamma] M_fld)
    (hval : ∀ x : B0L, algebraMap B01L M_fld (inc0_01 x) = valB0L x)
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z0B0L : Fin 5 → B0L) (hz0_0 : z0B0L 0 = 1)
    (hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (c23_0 c31_0 c12_0 : B0L)
    (hunit_0 : c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
      c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
      c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1)
    (u₂ u₃ Jinv : M_fld)
    (hz0_base : (fun j : Fin 4 => valB0L (z0B0L j.castSucc)) =
      ![1, algebraMap F M_fld (algebraMap LGamma[X] F Polynomial.X), u₂, u₃])
    (hJinv_M : Jinv *
      (MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) h_L)) -
       MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) h_L))) = 1) :
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    let toM_0 : B0L →ₐ[K] M_fld := (IsScalarTower.toAlgHom K B01L M_fld).comp inc0_01
    HodgeComputer.CechDeRham.deRhamMap toM_0 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0) =
      (-(Jinv * algebraMap LGamma M_fld rL)) •
        HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K F M_fld) 2
          (HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL)) := by
  intro rL toM_0
  let ML := M.map (algebraMap K LGamma)
  let MR1 := M.map (algebraMap K R1)
  let Q2' := linChangeHom ML Q2_L
  let h' := linChangeHom ML h_L
  let TM : M_fld := algebraMap LGamma[X] M_fld Polynomial.X
  have hTM_eq : TM = algebraMap F M_fld (algebraMap LGamma[X] F Polynomial.X) :=
    IsScalarTower.algebraMap_apply LGamma[X] F M_fld Polynomial.X
  have hTM_laurent : TM = algebraMap LGamma[T;T⁻¹] M_fld (LaurentPolynomial.T 1) := by
    rw [← Polynomial.toLaurent_X]
    exact IsScalarTower.algebraMap_apply LGamma[X] LGamma[T;T⁻¹] M_fld Polynomial.X
  obtain ⟨hQ_rel_0, hh_rel_0, _, _, _, _, _, _⟩ :=
    dvr_comp_rel_eul_chart0 M A' hA'_eq z0B0L hz0_0 hQ2_B0L hh_B0L hz4_B0L
  have hpd_Q2 : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 Q2_R1)) =
      MvPolynomial.pderiv k Q2' := fun k => by dsimp only [Q2', ML]; rw [← dvr_Q2_R1_map M, MvPolynomial.pderiv_map]
  have hpd_h : ∀ k : Fin 4, MvPolynomial.map r1ToLGamma (MvPolynomial.pderiv k (linChangeHom MR1 h_R1)) =
      MvPolynomial.pderiv k h' := fun k => by dsimp only [h', ML]; rw [← dvr_h_R1_map M, MvPolynomial.pderiv_map]
  have htoM_0 : ∀ x : B0L, toM_0 x = valB0L x := hval
  have hdt_rL : KaehlerDifferential.D K LGamma tParamL = rL • bL 0 := by
    have hrep := bL.sum_repr (KaehlerDifferential.D K LGamma tParamL)
    rw [Fin.sum_univ_one] at hrep
    exact hrep.symm
  have hdt1_B0L := (wedge2_eq_mu_of_unit_jac
    (KaehlerDifferential.D K B0L (algebraMap LGamma B0L tParamL))
    (KaehlerDifferential.D K B0L (z0B0L 1)) (KaehlerDifferential.D K B0L (z0B0L 2)) (KaehlerDifferential.D K B0L (z0B0L 3))
    (dvrDtQ M z0B0L) (dvrDQ M z0B0L 1) (dvrDQ M z0B0L 2) (dvrDQ M z0B0L 3)
    (dvrDth M z0B0L) (dvrDh M z0B0L 1) (dvrDh M z0B0L 2) (dvrDh M z0B0L 3)
    c23_0 c31_0 c12_0 hQ_rel_0 hh_rel_0 hunit_0).1
  have hdt1_M := congrArg (HodgeComputer.CechDeRham.deRhamAlgMap toM_0) hdt1_B0L
  rw [map_mul, HodgeComputer.CechDeRham.deRhamAlgMap_ι, HodgeComputer.CechDeRham.deRhamAlgMap_ι, HodgeComputer.CechDeRham.kaehlerMap_D, HodgeComputer.CechDeRham.kaehlerMap_D,
    map_neg, deRhamAlgMap_smul_app] at hdt1_M
  have hJ23_M : toM_0 (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) =
      MvPolynomial.aeval ![1, TM, u₂, u₃] (MvPolynomial.pderiv 2 Q2') *
        MvPolynomial.aeval ![1, TM, u₂, u₃] (MvPolynomial.pderiv 3 h') -
      MvPolynomial.aeval ![1, TM, u₂, u₃] (MvPolynomial.pderiv 3 Q2') *
        MvPolynomial.aeval ![1, TM, u₂, u₃] (MvPolynomial.pderiv 2 h') := by
    change toM_0 (dvrDQ M z0B0L (2 : Fin 4).castSucc * dvrDh M z0B0L (3 : Fin 4).castSucc -
      dvrDQ M z0B0L (3 : Fin 4).castSucc * dvrDh M z0B0L (2 : Fin 4).castSucc) = _
    rw [htoM_0, map_sub, map_mul, map_mul, dvrDQ_castSucc, dvrDQ_castSucc, dvrDh_castSucc, dvrDh_castSucc]
    dsimp only [dvrEvR1]
    have hbase' : (⇑valB0L ∘ fun j : Fin 4 => z0B0L j.castSucc) = ![1, TM, u₂, u₃] := by
      rw [hTM_eq]; exact hz0_base
    rw [hpd_Q2, hpd_Q2, hpd_h, hpd_h, algHom_aeval_apply, algHom_aeval_apply, algHom_aeval_apply,
      algHom_aeval_apply, hbase']
  have hvol_M : (HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K F M_fld) 2
        (HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL))).1 =
      ExteriorAlgebra.ι M_fld (HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K LGamma M_fld) (bL 0)) *
      ExteriorAlgebra.ι M_fld (KaehlerDifferential.D K M_fld TM) := by
    rw [deRhamMap_comp_app, HodgeComputer.CechDeRham.deRhamMap_coe, FptCech.laurentVolumeForm_coe, map_mul,
      HodgeComputer.CechDeRham.deRhamAlgMap_ι, HodgeComputer.CechDeRham.deRhamAlgMap_ι]
    congr 1
    · rw [FptCech.laurentKaehlerBasis_zero, ← kaehlerMap_toAlgHom_eq, kaehlerMap_comp_app]
      have hmap : ((IsScalarTower.toAlgHom K F M_fld).comp (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F)).comp
          (IsScalarTower.toAlgHom K LGamma LGamma[T;T⁻¹]) = IsScalarTower.toAlgHom K LGamma M_fld :=
        AlgHom.ext fun a => by
          change algebraMap F M_fld (algebraMap LGamma[T;T⁻¹] F (LaurentPolynomial.C a)) = algebraMap LGamma M_fld a
          rw [LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply LGamma[T;T⁻¹] F M_fld,
            ← IsScalarTower.algebraMap_apply LGamma LGamma[T;T⁻¹] M_fld]
      rw [hmap]
    · rw [FptCech.laurentKaehlerBasis_one, HodgeComputer.CechDeRham.kaehlerMap_D]
      congr 2
      change algebraMap F M_fld (algebraMap LGamma[T;T⁻¹] F (LaurentPolynomial.T 1)) = TM
      rw [← IsScalarTower.algebraMap_apply LGamma[T;T⁻¹] F M_fld, hTM_laurent]
  have hdt_M : KaehlerDifferential.D K M_fld (toM_0 (algebraMap LGamma B0L tParamL)) =
      (algebraMap LGamma M_fld rL) • HodgeComputer.CechDeRham.kaehlerMap (IsScalarTower.toAlgHom K LGamma M_fld) (bL 0) := by
    rw [htoM_0, valB0L.commutes tParamL]
    change KaehlerDifferential.D K M_fld (IsScalarTower.toAlgHom K LGamma M_fld tParamL) = _
    rw [← HodgeComputer.CechDeRham.kaehlerMap_D, hdt_rL, HodgeComputer.CechDeRham.kaehlerMap_smul]; rfl
  have hz1_M : toM_0 (z0B0L 1) = TM := by
    rw [htoM_0, hTM_eq]
    exact congrFun hz0_base 1
  apply Subtype.ext
  rw [SetLike.val_smul, hvol_M]
  have h1 := congrArg ((-(Jinv)) • ·) hdt1_M
  rw [smul_neg, smul_smul, neg_mul, neg_smul, neg_smul, neg_neg, hJ23_M, hJinv_M, one_smul] at h1
  change (HodgeComputer.CechDeRham.deRhamMap toM_0 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0)).1 = _
  rw [HodgeComputer.CechDeRham.deRhamMap_coe]
  dsimp only [dvrMu0]
  rw [← h1, hdt_M, hz1_M, map_smul, Algebra.smul_mul_assoc, smul_smul, neg_smul]

private lemma dvr_comp_trace
    {F M_fld B0L B01L : Type} [Field F] [Field M_fld] [CharZero F]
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
    (hval : ∀ x : B0L, algebraMap B01L M_fld (inc0_01 x) = valB0L x)
    (M : Matrix (Fin 4) (Fin 4) K)
    (A' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) LGamma))
    (hA'_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) LGamma) ^ 37 =
      ∑ j : Fin 4, A' i j * linChangeHom (M.map (algebraMap K LGamma))
        (MvPolynomial.map (r1ToLGamma.comp zPolyToR1) (gensArtZPoly j)))
    (z0B0L : Fin 5 → B0L) (hz0_0 : z0B0L 0 = 1)
    (hQ2_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) Q2_L) = 0)
    (hh_B0L : MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (linChangeHom (M.map (algebraMap K LGamma)) h_L) = 0)
    (hz4_B0L : z0B0L 4 = -MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc)
      (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (c23_0 c31_0 c12_0 : B0L)
    (hunit_0 : c23_0 * (dvrDQ M z0B0L 2 * dvrDh M z0B0L 3 - dvrDQ M z0B0L 3 * dvrDh M z0B0L 2) +
      c31_0 * (dvrDQ M z0B0L 3 * dvrDh M z0B0L 1 - dvrDQ M z0B0L 1 * dvrDh M z0B0L 3) +
      c12_0 * (dvrDQ M z0B0L 1 * dvrDh M z0B0L 2 - dvrDQ M z0B0L 2 * dvrDh M z0B0L 1) = 1)
    (u₂ u₃ Jinv : M_fld)
    (S_B01L : B01L)
    (hS_M : algebraMap B01L M_fld S_B01L = (algebraMap F M_fld (algebraMap LGamma[X] F Polynomial.X))⁻¹)
    (hz0_base : (fun j : Fin 4 => valB0L (z0B0L j.castSucc)) =
      ![1, algebraMap F M_fld (algebraMap LGamma[X] F Polynomial.X), u₂, u₃])
    (hz4_val : valB0L (z0B0L 4) =
      -MvPolynomial.aeval ![1, algebraMap F M_fld (algebraMap LGamma[X] F Polynomial.X), u₂, u₃]
        (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma Q1_R1)))
    (hJinv_M : Jinv *
      (MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) h_L)) -
       MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 3 (linChangeHom (M.map (algebraMap K LGamma)) Q2_L)) *
        MvPolynomial.aeval ![1, algebraMap LGamma[X] M_fld Polynomial.X, u₂, u₃]
          (MvPolynomial.pderiv 2 (linChangeHom (M.map (algebraMap K LGamma)) h_L))) = 1)
    (θ_B01L : HodgeComputer.CechDeRham.deRhamModule K B01L 2)
    (hθ_B01L_eq : θ_B01L =
      dvrDeRhamSmul (S_B01L ^ 37 * inc0_01 ((MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 2) *
          MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 3) -
        MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 3) *
          MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 2)) *
        dvrRVal M z0B0L * dvrDth M z0B0L))
        (HodgeComputer.CechDeRham.deRhamMap inc0_01 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0))) :
    let rL : LGamma := bL.coord 0 (KaehlerDifferential.D K LGamma tParamL)
    let zF : F := algebraMap LGamma[X] F Polynomial.X
    let vM : Fin 4 → M_fld := ![1, algebraMap F M_fld zF, u₂, u₃]
    let ML := M.map (algebraMap K LGamma)
    let numM : M_fld :=
      MvPolynomial.aeval vM ((A' 0 2 * A' 1 3 - A' 0 3 * A' 1 2) *
        linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1))
    FptCech.deRhamTrace K F M_fld 2 (HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K B01L M_fld) 2 θ_B01L) =
      (-(algebraMap LGamma F rL * zF⁻¹ ^ 37 * Algebra.trace F M_fld (numM * Jinv))) •
        HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL) := by
  intro rL zF vM ML numM
  let MR1 := M.map (algebraMap K R1)
  let P4' := linChangeHom M (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2)
  let Q1' := linChangeHom ML (MvPolynomial.map r1ToLGamma Q1_R1)
  let toM_0 : B0L →ₐ[K] M_fld := (IsScalarTower.toAlgHom K B01L M_fld).comp inc0_01
  have hμ0_M := dvr_comp_trace_mu0 bL inc0_01 valB0L hval M A' hA'_eq z0B0L hz0_0 hQ2_B0L hh_B0L hz4_B0L
    c23_0 c31_0 c12_0 hunit_0 u₂ u₃ Jinv hz0_base hJinv_M
  have hθ_M : HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K B01L M_fld) 2 θ_B01L =
      (-(algebraMap LGamma M_fld rL * (algebraMap F M_fld zF)⁻¹ ^ 37 * (numM * Jinv))) •
        HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K F M_fld) 2
          (HodgeComputer.CechDeRham.deRhamMap (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F) 2 (FptCech.laurentVolumeForm bL)) := by
    rw [hθ_B01L_eq, dvrDeRhamSmul, HodgeComputer.CechDeRham.deRhamMap_smul, deRhamMap_comp_app]
    change algebraMap B01L M_fld _ • HodgeComputer.CechDeRham.deRhamMap toM_0 2 (dvrMu0 z0B0L c23_0 c31_0 c12_0) = _
    rw [hμ0_M, smul_smul]
    congr 1
    have hnum_eq : valB0L ((MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 2) *
          MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 3) -
        MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 0 3) *
          MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) (A' 1 2)) *
        dvrRVal M z0B0L * dvrDth M z0B0L) = numM := by
      have htest_eq : linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1) =
          (-Q1') * MvPolynomial.map (algebraMap K LGamma) P4' *
            MvPolynomial.map r1ToLGamma (derMvPoly derR1 (linChangeHom MR1 h_R1)) := by
        have hdh_R1 : polyCurveH (fun j => derR1 (zVarsR1 j)) = derMvPoly derR1 h_R1 := by
          ext e
          rw [derMvPoly_coeff]
          dsimp only [h_R1, polyCurveH, polyA, polyB]
          simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, map_add, map_sum]
          congr 1 <;> (refine Finset.sum_congr rfl fun idx _ => ?_; split_ifs <;> simp)
        dsimp only [testNumR1]
        rw [hdh_R1]
        simp only [map_mul, map_neg, map_pow, MvPolynomial.map_X]
        congr 1
        · congr 1
          simp only [P4', ML, map_linChangeHom, map_mul, map_pow, MvPolynomial.map_X]
        · dsimp only [MR1]
          rw [derMvPoly_linChangeHom, map_linChangeHom, dvr_ML_comp]
      dsimp only [numM]
      rw [htest_eq]
      dsimp only [dvrRVal, dvrDth, dvrEvR1]
      have hP4_ev : valB0L (MvPolynomial.aeval (fun j : Fin 4 => z0B0L j.castSucc) P4') =
          MvPolynomial.aeval vM (MvPolynomial.map (algebraMap K LGamma) P4') := by
        dsimp only [vM]; rw [← hz0_base]
        induction P4' using MvPolynomial.induction_on with
        | C c => simp [IsScalarTower.algebraMap_apply K LGamma M_fld]
        | add u v hu hv => simp [hu, hv]
        | mul_X u k hu => simp [hu]
      have hz4_ev : valB0L (z0B0L 4) = MvPolynomial.aeval vM (-Q1') := by
        rw [map_neg]; exact hz4_val
      have hcomp : (⇑valB0L ∘ fun j : Fin 4 => z0B0L j.castSucc) = vM := hz0_base
      rw [map_mul valB0L, map_mul valB0L, map_sub valB0L, map_mul valB0L, map_mul valB0L, map_mul valB0L,
        algHom_aeval_apply, algHom_aeval_apply, algHom_aeval_apply, algHom_aeval_apply, algHom_aeval_apply,
        hcomp, hP4_ev, hz4_ev]
      simp only [map_mul, map_sub]
      ring
    rw [map_mul, map_pow, hS_M, hval, hnum_eq]
    ring
  rw [hθ_M, FptCech.deRhamTrace_smul_map]
  congr 1
  have hcF : algebraMap LGamma M_fld rL * (algebraMap F M_fld zF)⁻¹ ^ 37 =
      algebraMap F M_fld (algebraMap LGamma F rL * zF⁻¹ ^ 37) := by
    rw [map_mul, map_pow, map_inv₀, ← IsScalarTower.algebraMap_apply LGamma F M_fld]
  rw [hcF, map_neg, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

private theorem regTraceBundle_proof : RegTraceBundle where
  dvr_comp_trace := @dvr_comp_trace

end RegTraceProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegTraceBundle :=
  FptGlobalOneForm.regTraceBundle_proof
