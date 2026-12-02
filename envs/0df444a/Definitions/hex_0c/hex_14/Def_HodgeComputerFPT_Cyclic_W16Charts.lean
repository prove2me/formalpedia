-- Prove2me | Definitions.hex_0c.hex_14.Def_HodgeComputerFPT_Cyclic_W16Charts
-- name    : HodgeComputerFPT_Cyclic_W16Charts
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:16:18.412396+00:00
-- url     : https://prove2.me/theorems/0c142480-ea43-5d2c-a303-139c42f10eb9
-- title:
--   ### Order-3 Reynolds Decomposition & Eigenspace Cohomology -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_Cyclic_W16Charts` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_87.hex_20.Def_HodgeComputerFPT_Cyclic_GlobalAPI
import Definitions.hex_30.hex_7c.Def_HodgeComputerFPT_Cyclic_SmoothCoordAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section W16ChartsSec

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}

/-- Construct `SmoothCoordData K A (f h₀) 2` on ANY localization `f : K[t₀,t₁,t₂] →ₐ[K] A`
(`IsLocalization.Away g`) whenever `f (∂_{k₀} h₀)` is a unit in `A`! -/
def smoothCoordData_of_localization {A : Type u} [CommRing A] [Algebra K A]
    (f : MvPolynomial (Fin 3) K →ₐ[K] A)
    (g : MvPolynomial (Fin 3) K)
    (hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away g A)
    (h₀ : MvPolynomial (Fin 3) K) (k₀ : Fin 3)
    (hu : IsUnit (f (MvPolynomial.pderiv k₀ h₀))) :
    SmoothCoordData K A (f h₀) 2 := by
  let R := MvPolynomial (Fin 3) K
  letI : Algebra R A := f.toRingHom.toAlgebra
  haveI : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  haveI : IsLocalization.Away g A := hloc
  haveI : Algebra.FormallyEtale R A := Algebra.FormallyEtale.of_isLocalization (Rₘ := A) (Submonoid.powers g)
  let eBC : A ⊗[R] KaehlerDifferential K R ≃ₗ[A] KaehlerDifferential K A :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R A
  let b3 : Module.Basis (Fin 3) A (KaehlerDifferential K A) :=
    ((poly3KaehlerBasis K).baseChange A).map eBC
  have hb3_apply : ∀ k : Fin 3, b3 k = KaehlerDifferential.D K A (f (MvPolynomial.X k)) := fun k => by
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, poly3KaehlerBasis_apply]
    change eBC (1 ⊗ₜ[R] KaehlerDifferential.D K R (MvPolynomial.X k)) = _
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  have hDh0 : KaehlerDifferential.D K A (f h₀) =
      ∑ k : Fin 3, f (MvPolynomial.pderiv k h₀) • b3 k := by
    have h1 := congrArg (KaehlerDifferential.map K K R A) (poly3KaehlerBasis_D K h₀)
    rw [KaehlerDifferential.map_D, map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smulₛₗ, KaehlerDifferential.map_D, hb3_apply]
    rfl
  let idxEquiv : Option (Fin 2) ≃ Fin 3 :=
    Equiv.ofBijective (fun o => match o with | none => k₀ | some r => k₀.succAbove r)
      ⟨fun a b h => by
        cases a <;> cases b
        · rfl
        · exact absurd h.symm (Fin.succAbove_ne k₀ _)
        · exact absurd h (Fin.succAbove_ne k₀ _)
        · exact congrArg some (Fin.succAbove_right_injective h),
       fun k => by
        by_cases hk : k = k₀
        · exact ⟨none, hk.symm⟩
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
          exact ⟨some r, rfl⟩⟩
  let bOld : Module.Basis (Option (Fin 2)) A (KaehlerDifferential K A) := b3.reindex idxEquiv.symm
  have hbOld_none : bOld none = b3 k₀ := by
    rw [Module.Basis.reindex_apply]; rfl
  have hbOld_some : ∀ r : Fin 2, bOld (some r) = b3 (k₀.succAbove r) := fun r => by
    rw [Module.Basis.reindex_apply]; rfl
  have hDh0' : KaehlerDifferential.D K A (f h₀) =
      f (MvPolynomial.pderiv k₀ h₀) • bOld none +
        ∑ r : Fin 2, f (MvPolynomial.pderiv (k₀.succAbove r) h₀) • bOld (some r) := by
    rw [hDh0, ← Equiv.sum_comp idxEquiv, Fintype.sum_option]
    simp only [hbOld_none, hbOld_some]
    rfl
  let uinv : A := (hu.unit⁻¹ : Aˣ).1
  have hu_mul : f (MvPolynomial.pderiv k₀ h₀) * uinv = 1 := hu.mul_val_inv
  have hu_mul' : uinv * f (MvPolynomial.pderiv k₀ h₀) = 1 := hu.val_inv_mul
  let T : KaehlerDifferential K A →ₗ[A] KaehlerDifferential K A :=
    bOld.constr A (fun o => match o with
      | none => KaehlerDifferential.D K A (f h₀)
      | some r => bOld (some r))
  let Tinv : KaehlerDifferential K A →ₗ[A] KaehlerDifferential K A :=
    bOld.constr A (fun o => match o with
      | none => uinv • (bOld none - ∑ r : Fin 2, f (MvPolynomial.pderiv (k₀.succAbove r) h₀) • bOld (some r))
      | some r => bOld (some r))
  have hTTinv : T.comp Tinv = LinearMap.id := by
    apply bOld.ext; intro o; cases o with
    | none =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Tinv, Module.Basis.constr_basis,
        map_smul, map_sub, map_sum, T, hDh0']
      rw [add_sub_cancel_right, smul_smul, hu_mul', one_smul]
    | some r =>
      simp [T, Tinv]
  have hTinvT : Tinv.comp T = LinearMap.id := by
    apply bOld.ext; intro o; cases o with
    | none =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Module.Basis.constr_basis, hDh0',
        map_add, map_smul, map_sum, Tinv]
      rw [smul_smul, hu_mul, one_smul, sub_add_cancel]
    | some r =>
      simp [T, Tinv]
  let eCh : KaehlerDifferential K A ≃ₗ[A] KaehlerDifferential K A :=
    LinearEquiv.ofLinearMap T Tinv hTTinv hTinvT
  exact
    { s := fun r => f (MvPolynomial.X (k₀.succAbove r))
      basis := bOld.map eCh
      basis_none := by
        rw [Module.Basis.map_apply]
        change T (bOld none) = _
        rw [Module.Basis.constr_basis]
      basis_some := fun r => by
        rw [Module.Basis.map_apply]
        change T (bOld (some r)) = _
        rw [Module.Basis.constr_basis]
        dsimp only
        rw [hbOld_some, hb3_apply] }

/-- On any intersection `W_α` of `smoothCover16` where `(α 0) = (i, j)` with `i ≠ j`,
`ProjSecAway (p3ZeroEquiv K) (X_i · w16InterTail H α)` carries a `SmoothCoordData K _ (hInAway ...) 2`! -/
def smoothChartData_w16 (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16)
    (hne : (w16Pair (α 0)).1 ≠ (w16Pair (α 0)).2) :
    SmoothCoordData K
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X (w16Pair (α 0)).1 * w16InterTail H α))
      (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
        (w16InterTail_mem hS.isHomog α)) 2 := by
  let i := (w16Pair (α 0)).1
  let j := (w16Pair (α 0)).2
  let G := w16InterTail H α
  have hG : G ∈ P3Grad K (w16InterTailDeg α) := w16InterTail_mem hS.isHomog α
  -- Map `MvPolynomial (Fin 3) K ≃ₐ[K] Away (X i) →ₐ[K] Away (X i * G)`!
  let f : MvPolynomial (Fin 3) K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
    (projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
  have hchart_dehomog : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d),
      (p3AwayEquivPoly K i).symm (dehomogPoly K i P) =
        HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) d P
          (by simpa [smul_eq_mul, mul_one] using hP) := by
    intro d P hP
    have hrhs : p3AwayEquivPoly K i
        (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) d P
          (by simpa [smul_eq_mul, mul_one] using hP)) = dehomogPoly K i P := by
      change IsLocalization.Away.lift (MvPolynomial.X i)
          (by rw [show (dehomogPoly K i).toRingHom (MvPolynomial.X i) = 1 from dehomogPoly_X_self K i]; exact isUnit_one)
          (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) d P _).val = dehomogPoly K i P
      rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
          IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, dehomogPoly_X_self, one_pow, one_mul]
    rw [← hrhs]
    exact (p3AwayEquivPoly K i).symm_apply_apply _
  have hf_H : f (dehomogPoly K i H) = hInAway K H hS.isHomog i G hG := by
    change projAwayMapAlg (p3ZeroEquiv K) hG rfl ((p3AwayEquivPoly K i).symm (dehomogPoly K i H)) = _
    rw [hchart_dehomog H hS.isHomog]
    apply HomogeneousLocalization.val_injective
    dsimp only [hInAway]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
  have hloc : letI := f.toRingHom.toAlgebra; IsLocalization.Away (dehomogPoly K i G)
      (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) := by
    let _ : Algebra (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i))
        (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) :=
      (HomogeneousLocalization.awayMap (P3Grad K) hG rfl).toAlgebra
    have hloc1 : IsLocalization.Away
        (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG)
        (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) :=
      HomogeneousLocalization.Away.isLocalization_mul (mem_P3Grad_X K i) hG rfl one_ne_zero
    have hg_eq : (p3AwayEquivPoly K i).symm (dehomogPoly K i G) =
        HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG := by
      rw [hchart_dehomog G hG]
      apply HomogeneousLocalization.val_injective
      simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
    let _ := f.toRingHom.toAlgebra
    have h_alg : ∀ r : MvPolynomial (Fin 3) K,
        algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) r =
          HomogeneousLocalization.awayMap (P3Grad K) hG rfl ((p3AwayEquivPoly K i).symm r) := fun _ => rfl
    constructor; constructor
    · rintro ⟨_, n, rfl⟩
      rw [map_pow, h_alg, hg_eq]
      exact (IsLocalization.Away.algebraMap_isUnit (S := HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G))
        (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG)).pow n
    · intro z
      have hz_surj := @IsLocalization.surj _ _
        (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG))
        (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) _ _ hloc1 z
      obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := hz_surj
      refine ⟨⟨p3AwayEquivPoly K i a, ⟨(dehomogPoly K i G) ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
      have hLHS : algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
            ((dehomogPoly K i G) ^ n) =
          HomogeneousLocalization.awayMap (P3Grad K) hG rfl
            (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG ^ n) := by
        rw [h_alg, map_pow, hg_eq]; rfl
      have hRHS : algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
            (p3AwayEquivPoly K i a) =
          HomogeneousLocalization.awayMap (P3Grad K) hG rfl a := by
        let a' : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i) := a
        rw [h_alg]
        exact congrArg (HomogeneousLocalization.awayMap (P3Grad K) hG rfl)
          ((p3AwayEquivPoly K i).symm_apply_apply a')
      change z * algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
            ((dehomogPoly K i G) ^ n) =
        algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G))
          (p3AwayEquivPoly K i a)
      rw [hLHS, hRHS]
      exact ha
    · intro x y hxy
      have hxy' : HomogeneousLocalization.awayMap (P3Grad K) hG rfl ((p3AwayEquivPoly K i).symm x) =
          HomogeneousLocalization.awayMap (P3Grad K) hG rfl ((p3AwayEquivPoly K i).symm y) := hxy
      have hex := @IsLocalization.exists_of_eq _ _
        (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG))
        (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) _ _ hloc1 _ _ hxy'
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := hex
      refine ⟨⟨(dehomogPoly K i G) ^ n, ⟨n, rfl⟩⟩, ?_⟩
      apply (p3AwayEquivPoly K i).symm.injective
      change (p3AwayEquivPoly K i).symm ((dehomogPoly K i G) ^ n * x) =
        (p3AwayEquivPoly K i).symm ((dehomogPoly K i G) ^ n * y)
      rw [map_mul, map_mul, map_pow, hg_eq]
      exact hn
  let k₀ : Fin 3 := (Fin.exists_succAbove_eq (Ne.symm hne)).choose
  have hk₀ : i.succAbove k₀ = j := (Fin.exists_succAbove_eq (Ne.symm hne)).choose_spec
  have hpd_unit : IsUnit (f (MvPolynomial.pderiv k₀ (dehomogPoly K i H))) := by
    rw [pderiv_dehomogPoly K i k₀ H, hk₀]
    change IsUnit (projAwayMapAlg (p3ZeroEquiv K) hG rfl
      ((p3AwayEquivPoly K i).symm (dehomogPoly K i (MvPolynomial.pderiv j H))))
    rw [hchart_dehomog (MvPolynomial.pderiv j H) (pderiv_isHomog_five hS.isHomog j)]
    -- In `Away (X i * G)`, `(∂_j H) * G^5 / (X i * G)^5` is a unit because `∂_j H` divides `G`!
    have hG_eq : G = MvPolynomial.pderiv j H * ∏ k : Fin q, w16Poly H (α k.succ) := by
      simp only [G, w16InterTail, w16Factor, j, hne, ↓reduceIte]
    let tail := ∏ k : Fin q, w16Poly H (α k.succ)
    have htail_deg : tail ∈ P3Grad K (∑ k : Fin q, w16PolyDeg (α k.succ)) := by
      have hprod : ∀ (s : Finset (Fin q)),
          ∏ k ∈ s, w16Poly H (α k.succ) ∈ P3Grad K (∑ k ∈ s, w16PolyDeg (α k.succ)) := by
        classical
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using (SetLike.one_mem_graded (A := P3Grad K))
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          exact SetLike.mul_mem_graded (w16Poly_mem hS.isHomog _) ih
      exact hprod Finset.univ
    have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + w16InterTailDeg α) :=
      SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
    have hdeg_inv : (MvPolynomial.X i) ^ 6 * tail ∈ P3Grad K (1 + w16InterTailDeg α) := by
      have hX6 : (MvPolynomial.X i) ^ 6 ∈ P3Grad K 6 := by
        simpa using SetLike.pow_mem_graded 6 (mem_P3Grad_X K i)
      have hmul := SetLike.mul_mem_graded hX6 htail_deg
      have heq : 6 + ∑ k : Fin q, w16PolyDeg (α k.succ) = 1 + w16InterTailDeg α := by
        simp only [w16InterTailDeg, w16FactorDeg, hne, ↓reduceIte]; omega
      simpa [heq] using hmul
    let invPD : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      HomogeneousLocalization.Away.mk (P3Grad K) hXG 1 ((MvPolynomial.X i) ^ 6 * tail)
        (by simpa [one_smul] using hdeg_inv)
    refine isUnit_iff_exists_inv.mpr ⟨invPD, ?_⟩
    apply HomogeneousLocalization.val_injective
    rw [ProjSecAway.val_mul, ProjSecAway.val_one]
    dsimp only [invPD]
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one, mul_one]
    conv_rhs => rw [show (MvPolynomial.X i * G) ^ 5 * (MvPolynomial.X i * G) =
        (MvPolynomial.X i * G) ^ 5 * (MvPolynomial.X i * (MvPolynomial.pderiv j H * tail)) by
      rw [← hG_eq]]
    ring
  have hD := smoothCoordData_of_localization f (dehomogPoly K i G) hloc (dehomogPoly K i H) k₀ hpd_unit
  rw [hf_H] at hD
  exact hD

/-- When `i = j` in `W_α`, `hInAway i G` is ALREADY a unit in `ProjSecAway (p3ZeroEquiv K) (X_i · G)`! -/
lemma isUnit_hInAway_of_eq (hS : SmoothSextic K H) {q : ℕ} (α : Fin (q + 1) → Fin 16)
    (heq : (w16Pair (α 0)).1 = (w16Pair (α 0)).2) :
    IsUnit (hInAway K H hS.isHomog (w16Pair (α 0)).1 (w16InterTail H α)
      (w16InterTail_mem hS.isHomog α)) := by
  let i := (w16Pair (α 0)).1
  let G := w16InterTail H α
  have hG : G ∈ P3Grad K (w16InterTailDeg α) := w16InterTail_mem hS.isHomog α
  have hG_eq : G = H * ∏ k : Fin q, w16Poly H (α k.succ) := by
    simp only [G, w16InterTail, w16Factor, heq, ↓reduceIte]
  let tail := ∏ k : Fin q, w16Poly H (α k.succ)
  have htail_deg : tail ∈ P3Grad K (∑ k : Fin q, w16PolyDeg (α k.succ)) := by
    have hprod : ∀ (s : Finset (Fin q)),
        ∏ k ∈ s, w16Poly H (α k.succ) ∈ P3Grad K (∑ k ∈ s, w16PolyDeg (α k.succ)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (SetLike.one_mem_graded (A := P3Grad K))
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact SetLike.mul_mem_graded (w16Poly_mem hS.isHomog _) ih
    exact hprod Finset.univ
  have hXG : MvPolynomial.X i * G ∈ P3Grad K (1 + w16InterTailDeg α) :=
    SetLike.mul_mem_graded (mem_P3Grad_X K i) hG
  have hdeg_inv : (MvPolynomial.X i) ^ 7 * tail ∈ P3Grad K (1 + w16InterTailDeg α) := by
    have hX7 : (MvPolynomial.X i) ^ 7 ∈ P3Grad K 7 := by
      simpa using SetLike.pow_mem_graded 7 (mem_P3Grad_X K i)
    have hmul := SetLike.mul_mem_graded hX7 htail_deg
    have hdeq : 7 + ∑ k : Fin q, w16PolyDeg (α k.succ) = 1 + w16InterTailDeg α := by
      simp only [w16InterTailDeg, w16FactorDeg, heq, ↓reduceIte]; omega
    simpa [hdeq] using hmul
  let invH : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
    HomogeneousLocalization.Away.mk (P3Grad K) hXG 1 ((MvPolynomial.X i) ^ 7 * tail)
      (by simpa [one_smul] using hdeg_inv)
  refine isUnit_iff_exists_inv.mpr ⟨invH, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [ProjSecAway.val_mul, ProjSecAway.val_one]
  dsimp only [hInAway, invH]
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
      Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.mk_mul_mk, pow_one, mul_one]
  conv_rhs => rw [show (MvPolynomial.X i * G) ^ 6 * (MvPolynomial.X i * G) =
      (MvPolynomial.X i * G) ^ 6 * (MvPolynomial.X i * (H * tail)) by rw [← hG_eq]]
  ring

/-! #### Order-3 Reynolds Decomposition & Eigenspace Cohomology -/

end W16ChartsSec

end FptCyclicHomotopy


