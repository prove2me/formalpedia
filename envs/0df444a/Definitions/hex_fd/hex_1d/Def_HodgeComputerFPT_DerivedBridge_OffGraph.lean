-- Prove2me | Definitions.hex_fd.hex_1d.Def_HodgeComputerFPT_DerivedBridge_OffGraph
-- name    : HodgeComputerFPT_DerivedBridge_OffGraph
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:06:50.203208+00:00
-- url     : https://prove2.me/theorems/fd1dbe4b-e5ff-5f27-b655-6bf748de5759
-- title:
--   # Part 4: Off-Graph Affine Ring Hom `Sec sT A0_cyclic →ₐ[K] CubicExt (ιF genericH)` -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_DerivedBridge_OffGraph` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptDerivedBridge.lean

import Definitions.hex_31.hex_de.Def_HodgeComputerFPT_DerivedBridge_Base

set_option autoImplicit false

noncomputable section

namespace FptDerivedBridge

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap HodgeComputer.CechDeRham FptPurityBadLocus

local instance instGradedRingCycGradOffGraph : GradedRing cycGrad :=
  FptCyclicHomotopy.cyclicGradedRing K FptSymbols.genericH genericH_isHomogeneous

/-! ## Part 4: Off-Graph Affine Ring Hom `Sec sT A0_cyclic →ₐ[K] CubicExt (ιF genericH)` -/

section OffGraphToCubicFrac

/-- `genericH * F_Z` is nonzero in `MvPolynomial (Fin 4) K`. -/
theorem genericH_mul_F_Z_ne_zero : FptSymbols.genericH * F_Z ≠ 0 := by
  refine mul_ne_zero ?_ F_Z_ne_zero
  intro h0
  obtain ⟨D, hD⟩ := genericH_smoothSextic.jac_irrel
  have hmem := hD 0
  have hp0 : (Set.range fun i : Fin 4 => MvPolynomial.pderiv i FptSymbols.genericH) = {0} := by
    ext q
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; rw [h0, map_zero]
    · rintro rfl; exact ⟨0, by rw [h0, map_zero]⟩
  rw [hp0, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
  exact pow_ne_zero D (MvPolynomial.X_ne_zero (R := K) (0 : Fin 4)) hmem

section GenericOffGraph

variable {L : Type} [Field L] [CharZero L]

private abbrev Frac4L (L : Type) [Field L] := FractionRing (MvPolynomial (Fin 4) L)

private abbrev ιFrac4L (L : Type) [Field L] : MvPolynomial (Fin 4) L →ₐ[L] Frac4L L :=
  IsScalarTower.toAlgHom L (MvPolynomial (Fin 4) L) (Frac4L L)

/-- Polymorphic `L`-algebra map from the homogeneous away ring at `H * G` into `CubicExt (ιFrac4L H)`. -/
def valA0ToCubicFracGen (H G : MvPolynomial (Fin 4) L) (hH : H.IsHomogeneous 6)
    (hHG_ne : H * G ≠ 0) :
    letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
      FptCyclicHomotopy.cyclicGradedRing L H hH
    FptCyclicHomotopy.ProjSecAway (FptCyclicHomotopy.tkZeroEquiv L H)
      (FptCyclicHomotopy.ofBaseGraded L H (H * G)) →ₐ[L]
      FptCyclicHomotopy.CubicExt (ιFrac4L L H) := by
  letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
    FptCyclicHomotopy.cyclicGradedRing L H hH
  let HG := FptCyclicHomotopy.ofBaseGraded L H (H * G)
  let fBase : FptCyclicHomotopy.CubicExt H →ₐ[L] FptCyclicHomotopy.CubicExt (ιFrac4L L H) :=
    FptCyclicHomotopy.CubicExt.map (ιFrac4L L)
  have hne : ιFrac4L L (H * G) ≠ 0 := fun h0 =>
    hHG_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4L L) (h0.trans (map_zero _).symm))
  have hHu : IsUnit (fBase HG) := by
    have h1 : fBase HG =
        FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H) (ιFrac4L L (H * G)) := by
      apply FptCyclicHomotopy.CubicExt.ext
      · rfl
      · exact map_zero (ιFrac4L L)
      · exact map_zero (ιFrac4L L)
    rw [h1]
    exact hne.isUnit.map (FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H))
  let liftHG : Localization.Away HG →ₐ[L] FptCyclicHomotopy.CubicExt (ιFrac4L L H) :=
    { toRingHom := IsLocalization.Away.lift HG hHu
      commutes' := fun c => by
        change IsLocalization.Away.lift HG hHu
            (algebraMap (FptCyclicHomotopy.CubicExt H) _
              (algebraMap L (FptCyclicHomotopy.CubicExt H) c)) = _
        rw [IsLocalization.Away.lift_eq]
        exact fBase.commutes c }
  exact liftHG.comp
    { toRingHom := FptCyclicHomotopy.ProjSecAway.valHom (FptCyclicHomotopy.tkZeroEquiv L H) HG
      commutes' := fun _ => rfl }

/-- Exact evaluation of `valA0ToCubicFracGen` on homogeneous fractions `x / (H * G)^n`. -/
theorem valA0ToCubicFracGen_mk (H G : MvPolynomial (Fin 4) L) (hH : H.IsHomogeneous 6)
    (dG : ℕ) (hG : G.IsHomogeneous dG) (hHG_ne : H * G ≠ 0) (n : ℕ)
    (x : FptCyclicHomotopy.CubicExt (A := MvPolynomial (Fin 4) L) H)
    (hx : x ∈ FptCyclicHomotopy.cyclicGrading L H (n • (6 + dG))) :
    letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
      FptCyclicHomotopy.cyclicGradedRing L H hH
    valA0ToCubicFracGen H G hH hHG_ne
        (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H)
          ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) n x hx) =
      ⟨(ιFrac4L L (H * G))⁻¹ ^ n * ιFrac4L L x.p0,
       (ιFrac4L L (H * G))⁻¹ ^ n * ιFrac4L L x.p1,
       (ιFrac4L L (H * G))⁻¹ ^ n * ιFrac4L L x.p2⟩ := by
  let _ : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
    FptCyclicHomotopy.cyclicGradedRing L H hH
  let HG := FptCyclicHomotopy.ofBaseGraded L H (H * G)
  let fBase : FptCyclicHomotopy.CubicExt H →ₐ[L] FptCyclicHomotopy.CubicExt (ιFrac4L L H) :=
    FptCyclicHomotopy.CubicExt.map (ιFrac4L L)
  have hne : ιFrac4L L (H * G) ≠ 0 := fun h0 =>
    hHG_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4L L) (h0.trans (map_zero _).symm))
  have hu : IsUnit (FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H) (ιFrac4L L (H * G))) :=
    hne.isUnit.map (FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H))
  apply (hu.pow n).mul_right_cancel
  have hHu : IsUnit (fBase.toRingHom HG) := by
    have h1 : fBase HG =
        FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H) (ιFrac4L L (H * G)) := by
      apply FptCyclicHomotopy.CubicExt.ext
      · rfl
      · exact map_zero (ιFrac4L L)
      · exact map_zero (ιFrac4L L)
    change IsUnit (fBase HG)
    rw [h1]; exact hu
  have hlift : ∀ y : FptCyclicHomotopy.CubicExt H,
      IsLocalization.Away.lift HG hHu
        (algebraMap (FptCyclicHomotopy.CubicExt H) (Localization.Away HG) y) = fBase y :=
    fun y => IsLocalization.Away.lift_eq HG hHu y
  have hofHG : fBase (HG ^ n) =
      FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H) (ιFrac4L L (H * G)) ^ n := by
    rw [map_pow]; congr 1
    apply FptCyclicHomotopy.CubicExt.ext
    · rfl
    · exact map_zero (ιFrac4L L)
    · exact map_zero (ιFrac4L L)
  change IsLocalization.Away.lift HG hHu
      (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H)
        ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) n x hx).val *
      FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H) (ιFrac4L L (H * G)) ^ n = _
  conv_lhs => rw [← hofHG, ← hlift (HG ^ n), ← map_mul, HomogeneousLocalization.Away.val_mk]
  have hcan : (Localization.mk x (⟨HG ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers HG) : Localization.Away HG) *
      algebraMap (FptCyclicHomotopy.CubicExt H) (Localization.Away HG) (HG ^ n) =
      algebraMap (FptCyclicHomotopy.CubicExt H) (Localization.Away HG) x := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
  change IsLocalization.Away.lift HG hHu
      ((Localization.mk x (⟨HG ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers HG) : Localization.Away HG) *
        algebraMap (FptCyclicHomotopy.CubicExt H) (Localization.Away HG) (HG ^ n)) = _
  rw [hcan, hlift x]
  have hpow_base : FptCyclicHomotopy.CubicExt.ofBase (K := L) (h := ιFrac4L L H)
      (ιFrac4L L (H * G)) ^ n = ⟨ιFrac4L L (H * G) ^ n, 0, 0⟩ := by
    rw [← map_pow]; rfl
  rw [hpow_base]
  have hcancel : ∀ a : Frac4L L,
      (ιFrac4L L (H * G))⁻¹ ^ n * a * (ιFrac4L L (H * G)) ^ n = a := fun a => by
    calc (ιFrac4L L (H * G))⁻¹ ^ n * a * (ιFrac4L L (H * G)) ^ n
        = a * ((ιFrac4L L (H * G))⁻¹ * ιFrac4L L (H * G)) ^ n := by rw [mul_pow]; ring
      _ = a := by rw [inv_mul_cancel₀ hne, one_pow, mul_one]
  apply FptCyclicHomotopy.CubicExt.ext <;>
    simp only [fBase, FptCyclicHomotopy.CubicExt.map,
      FptCyclicHomotopy.CubicExt.mul_p0, FptCyclicHomotopy.CubicExt.mul_p1,
      FptCyclicHomotopy.CubicExt.mul_p2, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, mul_zero, add_zero, zero_add, sub_zero] <;>
    exact (hcancel _).symm

/-- Polymorphic `L`-algebra map `Sec (sT L H hH) D_+(H * G) →ₐ[L] CubicExt (ιFrac4L L H)`. -/
abbrev secA0ToCubicFracGen (H G : MvPolynomial (Fin 4) L) (hH : H.IsHomogeneous 6)
    (dG : ℕ) (hG : G.IsHomogeneous dG) (hHG_ne : H * G ≠ 0) :
    letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
      FptCyclicHomotopy.cyclicGradedRing L H hH
    Sec (FptCyclicHomotopy.sT L H hH)
      (Proj.basicOpen (FptCyclicHomotopy.cyclicGrading L H)
        (FptCyclicHomotopy.ofBaseGraded L H (H * G))) →ₐ[L]
      FptCyclicHomotopy.CubicExt (ιFrac4L L H) :=
  letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
    FptCyclicHomotopy.cyclicGradedRing L H hH
  (valA0ToCubicFracGen H G hH hHG_ne).comp
    (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
      ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) (by omega)).symm.toAlgHom

private lemma secA0ToCubicFracGen_comp_res_openTH_aux (H G : MvPolynomial (Fin 4) L)
    (hH : H.IsHomogeneous 6) (dG : ℕ) (hG : G.IsHomogeneous dG)
    (hle_open :
      letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
        FptCyclicHomotopy.cyclicGradedRing L H hH
      Proj.basicOpen (FptCyclicHomotopy.cyclicGrading L H)
        (FptCyclicHomotopy.ofBaseGraded L H (H * G)) ≤ FptCyclicHomotopy.openTH hH)
    (valF :
      letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
        FptCyclicHomotopy.cyclicGradedRing L H hH
      FptCyclicHomotopy.ProjSecAway (FptCyclicHomotopy.tkZeroEquiv L H)
        (FptCyclicHomotopy.ofBaseGraded L H (H * G)) →ₐ[L]
        FptCyclicHomotopy.CubicExt (ιFrac4L L H))
    (n : ℕ) (x : FptCyclicHomotopy.CubicExt (A := MvPolynomial (Fin 4) L) H)
    (hx : x ∈ FptCyclicHomotopy.cyclicGrading L H (n • 6)) :
    letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
      FptCyclicHomotopy.cyclicGradedRing L H hH
    (valF.comp
      (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
        ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) (by omega)).symm.toAlgHom)
        (secRes (FptCyclicHomotopy.sT L H hH) hle_open
          (FptCyclicHomotopy.secEquivOfEq (FptCyclicHomotopy.sT L H hH)
            (FptCyclicHomotopy.openTH_eq_basicOpen hH).symm
            (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
              ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (FptCyclicHomotopy.mem_P3Grad_of_isHomog L hH))
              (by omega)
              (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H)
                ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (FptCyclicHomotopy.mem_P3Grad_of_isHomog L hH))
                n x hx)))) =
      valF (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H)
        ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) n
        (x * FptCyclicHomotopy.ofBaseGraded L H G ^ n)
        (by
          have h1 := SetLike.mul_mem_graded hx
            (SetLike.pow_mem_graded n ((FptCyclicHomotopy.ofBaseGraded L H).map_mem hG))
          rwa [show n • 6 + n • dG = n • (6 + dG) by simp only [smul_eq_mul]; ring] at h1)) := by
  let _ : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
    FptCyclicHomotopy.cyclicGradedRing L H hH
  have hmul : FptCyclicHomotopy.ofBaseGraded L H (H * G) =
      FptCyclicHomotopy.ofBaseGraded L H H * FptCyclicHomotopy.ofBaseGraded L H G :=
    map_mul (FptCyclicHomotopy.ofBaseGraded L H) H G
  have hG_mem : FptCyclicHomotopy.ofBaseGraded L H G ∈ FptCyclicHomotopy.cyclicGrading L H dG :=
    (FptCyclicHomotopy.ofBaseGraded L H).map_mem hG
  have hH_mem : FptCyclicHomotopy.ofBaseGraded L H H ∈ FptCyclicHomotopy.cyclicGrading L H 6 :=
    (FptCyclicHomotopy.ofBaseGraded L H).map_mem hH
  have hle_basic : Proj.basicOpen (FptCyclicHomotopy.cyclicGrading L H)
        (FptCyclicHomotopy.ofBaseGraded L H (H * G)) ≤
      Proj.basicOpen (FptCyclicHomotopy.cyclicGrading L H) (FptCyclicHomotopy.ofBaseGraded L H H) := by
    rw [hmul, Proj.basicOpen_mul]; exact inf_le_left
  let z : FptCyclicHomotopy.ProjSecAway (FptCyclicHomotopy.tkZeroEquiv L H)
      (FptCyclicHomotopy.ofBaseGraded L H H) :=
    HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H) hH_mem n x hx
  have hres_comp : secRes (FptCyclicHomotopy.sT L H hH) hle_open
        (FptCyclicHomotopy.secEquivOfEq (FptCyclicHomotopy.sT L H hH)
          (FptCyclicHomotopy.openTH_eq_basicOpen hH).symm
          (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H) hH_mem (by omega) z)) =
      secRes (FptCyclicHomotopy.sProj (FptCyclicHomotopy.tkZeroEquiv L H)) hle_basic
        (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H) hH_mem (by omega) z) := by
    change ((secRes (FptCyclicHomotopy.sT L H hH) hle_open).comp
      (secRes (FptCyclicHomotopy.sT L H hH) (le_of_eq (FptCyclicHomotopy.openTH_eq_basicOpen hH)))) _ = _
    rw [secRes_comp]; rfl
  rw [hres_comp]
  have hproj_res := FptCyclicHomotopy.projBasicOpenSecEquiv_res
    (FptCyclicHomotopy.tkZeroEquiv L H) hH_mem (by omega) hG_mem hmul hle_basic z
  rw [hproj_res]
  change valF
    ((FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
        ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) (by omega)).symm
      ((FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
        ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (hH.mul hG)) (by omega))
        (FptCyclicHomotopy.projAwayMapAlg (FptCyclicHomotopy.tkZeroEquiv L H) hG_mem hmul z))) = _
  rw [AlgEquiv.symm_apply_apply]
  congr 1
  apply HomogeneousLocalization.val_injective
  rw [FptCyclicHomotopy.val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]

/-- Polymorphic compatibility of `secA0ToCubicFracGen` with restriction from `openTH`. -/
theorem secA0ToCubicFracGen_comp_res_openTH_mk (H G : MvPolynomial (Fin 4) L) (hH : H.IsHomogeneous 6)
    (dG : ℕ) (hG : G.IsHomogeneous dG) (hHG_ne : H * G ≠ 0) (hG_ne : G ≠ 0)
    (hle_open :
      letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
        FptCyclicHomotopy.cyclicGradedRing L H hH
      Proj.basicOpen (FptCyclicHomotopy.cyclicGrading L H)
        (FptCyclicHomotopy.ofBaseGraded L H (H * G)) ≤ FptCyclicHomotopy.openTH hH)
    (n : ℕ) (x : FptCyclicHomotopy.CubicExt (A := MvPolynomial (Fin 4) L) H)
    (hx : x ∈ FptCyclicHomotopy.cyclicGrading L H (n • 6)) :
    letI : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
      FptCyclicHomotopy.cyclicGradedRing L H hH
    secA0ToCubicFracGen H G hH dG hG hHG_ne
        (secRes (FptCyclicHomotopy.sT L H hH) hle_open
          (FptCyclicHomotopy.secEquivOfEq (FptCyclicHomotopy.sT L H hH)
            (FptCyclicHomotopy.openTH_eq_basicOpen hH).symm
            (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.tkZeroEquiv L H)
              ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (FptCyclicHomotopy.mem_P3Grad_of_isHomog L hH))
              (by omega)
              (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.cyclicGrading L H)
                ((FptCyclicHomotopy.ofBaseGraded L H).map_mem (FptCyclicHomotopy.mem_P3Grad_of_isHomog L hH))
                n x hx)))) =
      ⟨(ιFrac4L L H)⁻¹ ^ n * ιFrac4L L x.p0,
       (ιFrac4L L H)⁻¹ ^ n * ιFrac4L L x.p1,
       (ιFrac4L L H)⁻¹ ^ n * ιFrac4L L x.p2⟩ := by
  let _ : GradedRing (FptCyclicHomotopy.cyclicGrading L H) :=
    FptCyclicHomotopy.cyclicGradedRing L H hH
  refine (secA0ToCubicFracGen_comp_res_openTH_aux H G hH dG hG hle_open
      (valA0ToCubicFracGen H G hH hHG_ne) n x hx).trans ?_
  rw [valA0ToCubicFracGen_mk H G hH dG hG hHG_ne]
  have hG_ne_F : ιFrac4L L G ≠ 0 := fun h0 =>
    hG_ne (IsFractionRing.injective (MvPolynomial (Fin 4) L) (Frac4L L) (h0.trans (map_zero _).symm))
  have hofG_pow : FptCyclicHomotopy.ofBaseGraded L H G ^ n =
      FptCyclicHomotopy.ofBaseGraded L H (G ^ n) :=
    (map_pow (FptCyclicHomotopy.ofBaseGraded L H) G n).symm
  rw [hofG_pow]
  have hmul_comp : ∀ (a : MvPolynomial (Fin 4) L),
      (ιFrac4L L (H * G))⁻¹ ^ n * ιFrac4L L (a * G ^ n) = (ιFrac4L L H)⁻¹ ^ n * ιFrac4L L a := fun a => by
    rw [map_mul, mul_inv, mul_pow, map_mul, map_pow]
    calc (ιFrac4L L H)⁻¹ ^ n * (ιFrac4L L G)⁻¹ ^ n * (ιFrac4L L a * ιFrac4L L G ^ n)
        = (ιFrac4L L H)⁻¹ ^ n * ιFrac4L L a * ((ιFrac4L L G)⁻¹ * ιFrac4L L G) ^ n := by
          rw [mul_pow]; ring
      _ = (ιFrac4L L H)⁻¹ ^ n * ιFrac4L L a := by
          rw [inv_mul_cancel₀ hG_ne_F, one_pow, mul_one]
  have hmul_ofBase : ∀ (a : MvPolynomial (Fin 4) L),
      x * FptCyclicHomotopy.ofBaseGraded L H a = ⟨x.p0 * a, x.p1 * a, x.p2 * a⟩ := fun a => by
    apply FptCyclicHomotopy.CubicExt.ext <;>
      simp [FptCyclicHomotopy.CubicExt.mul_p0, FptCyclicHomotopy.CubicExt.mul_p1,
        FptCyclicHomotopy.CubicExt.mul_p2, FptCyclicHomotopy.ofBaseGraded,
        FptCyclicHomotopy.CubicExt.ofBase]
  rw [hmul_ofBase]
  apply FptCyclicHomotopy.CubicExt.ext <;> exact hmul_comp _

end GenericOffGraph

/-- Canonical `K`-algebra homomorphism `Sec sT A0_cyclic →ₐ[K] CubicExt (ιFrac4L K genericH)`. -/
abbrev secA0CyclicToCubicFrac :=
  secA0ToCubicFracGen FptSymbols.genericH F_Z genericH_isHomogeneous F_Z_deg F_Z_isHomogeneous
    genericH_mul_F_Z_ne_zero

/-- Compatibility of `secA0CyclicToCubicFrac` with restriction from `openTH` via
`projBasicOpenSecEquiv`: sending `x / H^n` on `openTH` to `A0_cyclic` and then into
`CubicExt (ιFrac4L K genericH)` yields `(ιFrac4L K H)⁻¹ ^ n * ιFrac4L K x`. -/
theorem secA0CyclicToCubicFrac_comp_res_openTH_mk (n : ℕ)
    (x : FptCyclicHomotopy.CubicExt (A := MvPolynomial (Fin 4) K) FptSymbols.genericH)
    (hx : x ∈ cycGrad (n • 6)) :
    secA0CyclicToCubicFrac
        (secRes sT_cyc A0_cyclic_le_openTH
          (FptCyclicHomotopy.secEquivOfEq sT_cyc
            (FptCyclicHomotopy.openTH_eq_basicOpen genericH_isHomogeneous).symm
            (FptCyclicHomotopy.projBasicOpenSecEquiv
              (FptCyclicHomotopy.tkZeroEquiv K FptSymbols.genericH)
              ((FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH).map_mem
                (FptCyclicHomotopy.mem_P3Grad_of_isHomog K genericH_isHomogeneous))
              (by omega)
              (HomogeneousLocalization.Away.mk cycGrad
                ((FptCyclicHomotopy.ofBaseGraded K FptSymbols.genericH).map_mem
                  (FptCyclicHomotopy.mem_P3Grad_of_isHomog K genericH_isHomogeneous))
                n x hx)))) =
      ⟨(ιFrac4L K FptSymbols.genericH)⁻¹ ^ n * ιFrac4L K x.p0,
       (ιFrac4L K FptSymbols.genericH)⁻¹ ^ n * ιFrac4L K x.p1,
       (ιFrac4L K FptSymbols.genericH)⁻¹ ^ n * ιFrac4L K x.p2⟩ :=
  secA0ToCubicFracGen_comp_res_openTH_mk FptSymbols.genericH F_Z genericH_isHomogeneous F_Z_deg
    F_Z_isHomogeneous genericH_mul_F_Z_ne_zero F_Z_ne_zero A0_cyclic_le_openTH n x hx

end OffGraphToCubicFrac

end FptDerivedBridge


