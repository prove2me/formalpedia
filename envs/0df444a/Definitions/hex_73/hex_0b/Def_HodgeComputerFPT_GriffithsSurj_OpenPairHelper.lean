-- Prove2me | Definitions.hex_73.hex_0b.Def_HodgeComputerFPT_GriffithsSurj_OpenPairHelper
-- name    : HodgeComputerFPT_GriffithsSurj_OpenPairHelper
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:52:52.541881+00:00
-- url     : https://prove2.me/theorems/730b590e-afde-5c90-b63a-8bb12931f634
-- title:
--   HodgeComputer definitions: GriffithsSurj OpenPairHelper
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_OpenPairHelper` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_21.hex_9a.Def_HodgeComputerFPT_GriffithsSurj_OpenHelper
import Theorems.hex_69.hex_3e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_open_inj

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section OpenPairDefs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

lemma openTH_iotaCub_u_mul_xi_sq (hH : H.IsHomogeneous 6) (r : Fin 4) :
    openTH_iotaCub hH r CubicExt.uElem *
        CubicExt.ofBase (K := K) (h := algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) H)
          ((algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) (MvPolynomial.X r)) ^ 2) =
      CubicExt.uElem :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_inj.{u}.openTH_iotaCub_u_mul_xi_sq hH r

lemma openTH_rho_scale (hH : H.IsHomogeneous 6) (p : ℕ) (i : Fin 4) (α : eulerSub H hH p) :
    deRhamMap (projSecToLocAway K (MvPolynomial.X i * H)) p (deRhamMap (openTH_rho hH i) p α.1.1) =
      (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * H)) (MvPolynomial.X i)) ^ 2 •
        deRhamMap (openTH_locHToXiH H i) p α.1.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_inj.{u}.openTH_rho_scale hH p i α

lemma openTH_omega_comm_eVi (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (i : Fin 4) :
    (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)).comp (omegaOpenTHAlg hS ζ hζ) =
      (openTH_eVi hS.isHomog i).toAlgHom.comp ((CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp
        ((openTH_eVi hS.isHomog i).symm.toAlgHom.comp (secRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i)))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_inj.{u}.openTH_omega_comm_eVi hS ζ hζ i

lemma openTH_hdiag_apply (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i : Fin 4)
    (ω : eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ (Int.ofNat p)) :
    let ω' : deRhamSec (sT K H hS.isHomog) (openTH hS.isHomog) p := ω.1
    deRhamMap (openTH_iotaCub hS.isHomog i) p
      (deRhamMap (openTH_eVi hS.isHomog i).symm.toAlgHom p
        (deRhamSecRes (sT K H hS.isHomog) (openTH_V_le hS.isHomog i) p ω')) =
    deRhamMap (cubicExtMapOfEq (openTH_locHToXiH H i) (openTH_locHToXiH_toPolyLoc H i H)) p
      (etale_twisted_equiv (isUnit_toPolyLoc_H H) ζ hζ p (openZetaToEulerFun hS ζ hζ p ω).1.1).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_inj.{u}.openTH_hdiag_apply hS ζ hζ p i ω

lemma openZetaToEulerFun_injective (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ) :
    Function.Injective (openZetaToEulerFun hS ζ hζ p) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_inj.{u}.openZetaToEulerFun_injective hS ζ hζ p

def openTH_omegaLoc (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) (i : Fin 4) : deRhamSec (sT K H hH) (openTH_V hH i) p :=
  deRhamMap (openTH_eVi hH i).toAlgHom p
    (etale_twisted_equiv (openTH_hhu hH i) ζ hζ p (deRhamMap (openTH_rho hH i) p α.1.1)).1

lemma openTH_opensInter_pair (hH : H.IsHomogeneous 6) (β : Fin 2 → Fin 4) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    opensInter (openTH_V hH) β =
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H))) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hV : ∀ r : Fin 4, openTH_V hH r =
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X r)) ⊓
        Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) := fun r => by
    rw [openTH_V, map_mul, Proj.basicOpen_mul]
  apply le_antisymm
  · rw [map_mul, map_mul, Proj.basicOpen_mul, Proj.basicOpen_mul]
    have h0 := opensInter_le (openTH_V hH) β 0
    have h1 := opensInter_le (openTH_V hH) β 1
    rw [hV] at h0 h1
    exact le_inf (h0.trans inf_le_left) (le_inf (h1.trans inf_le_left) (h0.trans inf_le_right))
  · rw [opensInter]
    refine le_iInf fun k => ?_
    rw [map_mul, map_mul, Proj.basicOpen_mul, Proj.basicOpen_mul, hV]
    fin_cases k
    · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
    · exact le_inf (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)

def openTH_eIJ (hH : H.IsHomogeneous 6) (β : Fin 2 → Fin 4) :
    CubicExt (hInAway K H hH (β 0) (MvPolynomial.X (β 1) * H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) (mem_P3Grad_of_isHomog K hH))) ≃ₐ[K]
      Sec (sT K H hH) (opensInter (openTH_V hH) β) :=
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  let hGij : MvPolynomial.X (β 1) * H ∈ P3Grad K 7 :=
    SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) (mem_P3Grad_of_isHomog K hH)
  (tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).trans
    ((projBasicOpenSecEquiv (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K (β 0)) hGij)) (by omega)).trans
      (secEquivOfEq (sT K H hH) (openTH_opensInter_pair hH β).symm))

omit [CharZero K] in
lemma openTH_hhuIJ (hH : H.IsHomogeneous 6) (i j : Fin 4) :
    IsUnit (hInAway K H hH i (MvPolynomial.X j * H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH))) := by
  have hGij : MvPolynomial.X j * H ∈ P3Grad K 7 :=
    SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH)
  let inv : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (MvPolynomial.X j * H)) :=
    HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hGij)
      1 (MvPolynomial.X i ^ 7 * MvPolynomial.X j) (by
        have h1 := SetLike.mul_mem_graded (SetLike.pow_mem_graded 7 (mem_P3Grad_X K i)) (mem_P3Grad_X K j)
        simpa [one_smul] using h1)
  refine isUnit_iff_exists_inv.mpr ⟨inv, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [ProjSecAway.val_mul, ProjSecAway.val_one]
  dsimp only [hInAway, inv]
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, pow_one]; ring⟩

def openTH_xiIJ (H : Poly4 K) (i j : Fin 4) :
    Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H)) :=
  Localization.mk (MvPolynomial.X j * H)
    (⟨MvPolynomial.X i * (MvPolynomial.X j * H), ⟨1, pow_one _⟩⟩ :
      Submonoid.powers (MvPolynomial.X i * (MvPolynomial.X j * H)))

omit [CharZero K] in
lemma openTH_xiIJ_mul (H : Poly4 K) (i j : Fin 4) :
    openTH_xiIJ H i j * algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) (MvPolynomial.X i) = 1 := by
  rw [← Localization.mk_one_eq_algebraMap]; dsimp only [openTH_xiIJ]
  rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩

def openTH_iotaIJ (hH : H.IsHomogeneous 6) (i j : Fin 4) :
    CubicExt (hInAway K H hH i (MvPolynomial.X j * H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH))) →ₐ[K]
      CubicExt (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) H) where
  toFun x :=
    ⟨projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) x.p0,
     (openTH_xiIJ H i j) ^ 2 * projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) x.p1,
     (openTH_xiIJ H i j) ^ 4 * projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) x.p2⟩
  map_one' := by apply CubicExt.ext <;> simp [CubicExt.one_p0, CubicExt.one_p1, CubicExt.one_p2]
  map_zero' := by apply CubicExt.ext <;> simp [CubicExt.zero_p0, CubicExt.zero_p1, CubicExt.zero_p2]
  map_add' x y := by
    apply CubicExt.ext <;> simp [CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, mul_add]
  commutes' c := by
    apply CubicExt.ext
    · exact (projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H))).commutes c
    · change (openTH_xiIJ H i j) ^ 2 * projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) 0 = 0
      rw [map_zero, mul_zero]
    · change (openTH_xiIJ H i j) ^ 4 * projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) 0 = 0
      rw [map_zero, mul_zero]
  map_mul' x y := by
    have hval_h : projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H))
        (hInAway K H hH i (MvPolynomial.X j * H)
          (SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH))) =
        (openTH_xiIJ H i j) ^ 6 *
          algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) H := by
      change (HomogeneousLocalization.Away.mk (P3Grad K)
        (SetLike.mul_mem_graded (mem_P3Grad_X K i)
          (SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH)))
        6 (H * (MvPolynomial.X j * H) ^ 6) _).val = _
      rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap]
      dsimp only [openTH_xiIJ]
      rw [Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one, SubmonoidClass.coe_pow, mul_pow]; ring⟩
    apply CubicExt.ext <;>
      simp only [CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, map_add, map_sub, map_mul, hval_h] <;> ring

omit [CharZero K] in
lemma openTH_isUnit_H_Lij (H : Poly4 K) (i j : Fin 4) :
    IsUnit (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) H) := by
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) (MvPolynomial.X i * (MvPolynomial.X j * H))
  rw [map_mul, map_mul] at hu; exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)

def openTH_locHToLij (H : Poly4 K) (i j : Fin 4) :
    PolyLoc H →ₐ[K] Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H)) where
  toRingHom := IsLocalization.Away.lift H (openTH_isUnit_H_Lij H i j)
  commutes' c := by
    change IsLocalization.Away.lift H (openTH_isUnit_H_Lij H i j)
      (algebraMap (Poly4 K) (PolyLoc H) (MvPolynomial.C c)) = _
    rw [IsLocalization.Away.lift_eq]; rfl

omit [CharZero K] in
lemma openTH_isUnit_XrH_Lij (H : Poly4 K) (i j r : Fin 4) (q : Poly4 K)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q) :
    IsUnit (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H)))
      (MvPolynomial.X r * H)) := by
  have hu := IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) (MvPolynomial.X i * (MvPolynomial.X j * H))
  have heq := congrArg (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H)))) hmul
  rw [heq, map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

def openTH_locrToLij (H : Poly4 K) (i j r : Fin 4) (q : Poly4 K)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q) :
    Localization.Away (MvPolynomial.X r * H) →ₐ[K]
      Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H)) where
  toRingHom := IsLocalization.Away.lift (MvPolynomial.X r * H) (openTH_isUnit_XrH_Lij H i j r q hmul)
  commutes' c := by
    change IsLocalization.Away.lift (MvPolynomial.X r * H) (openTH_isUnit_XrH_Lij H i j r q hmul)
      (algebraMap (Poly4 K) _ (MvPolynomial.C c)) = _
    rw [IsLocalization.Away.lift_eq]; rfl

omit [CharZero K] in
lemma openTH_locrToLij_algebraMap (H : Poly4 K) (i j r : Fin 4) (q : Poly4 K)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q) (P : Poly4 K) :
    openTH_locrToLij H i j r q hmul (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) P) =
      algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) P :=
  IsLocalization.Away.lift_eq (MvPolynomial.X r * H) (openTH_isUnit_XrH_Lij H i j r q hmul) P

end OpenPairDefs

/-- Internal Prop bundle for pairwise intersection gluing helpers. -/
structure GriffithsOpenPairProp : Prop where
  openTH_eIJ_symm_res_eVi : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hH : H.IsHomogeneous 6) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r)
    (x : CubicExt (hInAway K H hH r H (mem_P3Grad_of_isHomog K hH))),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
    have hGij : MvPolynomial.X (β 1) * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) hH6
    (openTH_eIJ hH β).symm (secRes (sT K H hH) hle (openTH_eVi hH r x)) =
      (tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).symm
        (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
          (tkAwayXiGEquivCubicExt K H hH r H hH6 x))
  openTH_hside : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
    (_hq : q ∈ P3Grad K 1)
    (_hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r),
    let Lij := Localization.Away (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H))
    deRhamMap (openTH_iotaIJ hH (β 0) (β 1)) p
      (deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
        (deRhamSecRes (sT K H hH) hle p (openTH_omegaLoc hH ζ hζ p α r))) =
      ⟨CubicExt.uElem (h := algebraMap (Poly4 K) Lij H) •
        (deRhamMap (CubicExt.ofBase (K := K) (h := algebraMap (Poly4 K) Lij H)) p
          (deRhamMap (openTH_locHToLij H (β 0) (β 1)) p α.1.1)).1,
       Submodule.smul_mem _ _ (deRhamMap _ p _).2⟩
  openTH_iotaIJ_inj : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i j : Fin 4)
    (y₁ y₂ : deRhamModule K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (MvPolynomial.X j * H))) p),
    deRhamMap (openTH_iotaIJ hH i j) p (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₁).1 =
      deRhamMap (openTH_iotaIJ hH i j) p (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₂).1 →
    y₁ = y₂

/-- Internal Prop bundle for `openTH_hres_eig_comm_deck`. -/
structure GriffithsOpenCocycleProp : Prop where
  openTH_hres_eig_comm_deck : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K) (_hq : q ∈ P3Grad K 1)
    (_hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r),
    (((openTH_eIJ hH β).symm.toAlgHom.comp ((secRes (sT K H hH) hle).comp (openTH_eVi hH r).toAlgHom))).comp
        (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom =
      (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp
        ((openTH_eIJ hH β).symm.toAlgHom.comp ((secRes (sT K H hH) hle).comp (openTH_eVi hH r).toAlgHom))

/-- Internal Prop bundle for `openZetaToEulerFun_glue_cocycle`. -/
structure GriffithsOpenGlueProp : Prop where
  openZetaToEulerFun_glue_cocycle : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p),
    let c0 : cechObj (sT K H hH) (openTH_V hH) p 0 := fun β =>
      deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 0) p (openTH_omegaLoc hH ζ hζ p α (β 0))
    cechDiff (sT K H hH) (openTH_V hH) p 0 c0 = 0

end FptGriffithsSurj


