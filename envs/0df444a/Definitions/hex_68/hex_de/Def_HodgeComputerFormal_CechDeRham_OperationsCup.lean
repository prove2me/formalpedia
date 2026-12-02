-- Prove2me | Definitions.hex_68.hex_de.Def_HodgeComputerFormal_CechDeRham_OperationsCup
-- name    : HodgeComputerFormal_CechDeRham_OperationsCup
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:14:23.94844+00:00
-- url     : https://prove2.me/theorems/68dea2f9-abb1-5086-8acf-63b8cec1c4d3
-- title:
--   HodgeComputer definitions: CechDeRham OperationsCup
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_OperationsCup` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Operations.lean

import Definitions.hex_3d.hex_92.Def_HodgeComputerFormal_CechDeRham_Operations1
import Theorems.hex_c0.hex_73.Thm_HodgeComputer_Formal_CechDeRham_operations_cup_leibniz

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section CupProductH

variable {K : Type u} [CommRing K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

theorem cechCup_totD (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) (y : (cechDeRhamBicomplex sX U).totObj n) :
    (cechDeRhamBicomplex sX U).totD (m + n) (cechCup sX U m n x y) =
      totObjCast sX U (Nat.succ_add m n)
        (cechCup sX U (m + 1) n ((cechDeRhamBicomplex sX U).totD m x) y) +
      (-1 : ℤ) ^ m • cechCup sX U m (n + 1) x ((cechDeRhamBicomplex sX U).totD n y) :=
  HodgeComputer.Formal.CechDeRham.operations_cup_leibniz.{u}.cechCup_totD sX U m n x y

lemma cechCup_pullback {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    (m n : ℕ) (x : (cechDeRhamBicomplex sY V).totObj m)
    (y : (cechDeRhamBicomplex sY V).totObj n) :
    (pullbackChainMap hf U V ρ hρ).f (Int.ofNat (m + n)) (cechCup sY V m n x y) =
      cechCup sX U m n
        ((pullbackChainMap hf U V ρ hρ).f (Int.ofNat m) x)
        ((pullbackChainMap hf U V ρ hρ).f (Int.ofNat n) y) :=
  HodgeComputer.Formal.CechDeRham.operations_cup_leibniz.{u}.cechCup_pullback sX hf U V ρ hρ m n x y

private lemma cechCupH_right_ker (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamComplex sX U).cycles (Int.ofNat m))
    (y : (cechDeRhamComplex sX U).cycles (Int.ofNat n))
    (hy : y ∈ (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat n)) :
    KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat (m + n))
      (cechCup sX U m n x.1 y.1) (by
        let x0 : (cechDeRhamBicomplex sX U).totObj m := x.1
        let y0 : (cechDeRhamBicomplex sX U).totObj n := y.1
        change (cechDeRhamBicomplex sX U).totD (m + n) (cechCup sX U m n x0 y0) = 0
        have hx : (cechDeRhamBicomplex sX U).totD m x0 = 0 := x.2
        have hy' : (cechDeRhamBicomplex sX U).totD n y0 = 0 := y.2
        rw [cechCup_totD, hx, hy', map_zero, LinearMap.zero_apply, map_zero, map_zero,
            smul_zero, add_zero]) = 0 := by
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  cases n with
  | zero =>
    obtain ⟨z, hz⟩ := hy
    have hz0 : z = PUnit.unit := rfl
    subst hz0
    let x0 : (cechDeRhamBicomplex sX U).totObj m := x.1
    let y0 : (cechDeRhamBicomplex sX U).totObj 0 := y.1
    have hy0 : y0 = 0 := by
      have h0 : (cechDeRhamComplex sX U).dEq (sub_add_cancel (0 : ℤ) 1) PUnit.unit = 0 := rfl
      rw [h0] at hz; exact hz.symm
    have hc0 : cechCup sX U m 0 x0 y0 = 0 := by rw [hy0, map_zero]
    have hcyc : (⟨cechCup sX U m 0 x0 y0, by
        change (cechDeRhamBicomplex sX U).totD (m + 0) (cechCup sX U m 0 x0 y0) = 0
        rw [hc0, map_zero]⟩ : (cechDeRhamComplex sX U).cycles (Int.ofNat (m + 0))) = 0 :=
      Subtype.ext hc0
    change (⟨cechCup sX U m 0 x0 y0, _⟩ :
        (cechDeRhamComplex sX U).cycles (Int.ofNat (m + 0))) ∈
      (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + 0))
    rw [hcyc]
    exact Submodule.zero_mem _
  | succ n' =>
    obtain ⟨y', hy'⟩ :=
      (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sX U) n' y.1).mp hy
    let x0 : (cechDeRhamBicomplex sX U).totObj m := x.1
    let y0 : (cechDeRhamBicomplex sX U).totObj (n' + 1) := y.1
    let y'0 : (cechDeRhamBicomplex sX U).totObj n' := y'
    change (cechDeRhamBicomplex sX U).totD n' y'0 = y0 at hy'
    refine (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sX U) (m + n') _).mpr
      ⟨(-1 : ℤ) ^ m • cechCup sX U m n' x0 y'0, ?_⟩
    change (cechDeRhamBicomplex sX U).totD (m + n')
        ((-1 : ℤ) ^ m • cechCup sX U m n' x0 y'0) = cechCup sX U m (n' + 1) x0 y0
    have hx : (cechDeRhamBicomplex sX U).totD m x0 = 0 := x.2
    rw [map_zsmul, cechCup_totD, hx, map_zero, LinearMap.zero_apply, map_zero, zero_add,
        smul_smul, ← pow_add, ← two_mul, pow_mul (-1 : ℤ) 2, neg_one_sq, one_pow,
        one_zsmul, hy']

private def cechCupH_right (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamComplex sX U).cycles (Int.ofNat m)) :
    (cechDeRhamComplex sX U).H (Int.ofNat n) →ₗ[K]
      (cechDeRhamComplex sX U).H (Int.ofNat (m + n)) :=
  Submodule.liftQ _
    { toFun := fun y =>
        KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat (m + n))
          (cechCup sX U m n x.1 y.1) (by
            let x0 : (cechDeRhamBicomplex sX U).totObj m := x.1
            let y0 : (cechDeRhamBicomplex sX U).totObj n := y.1
            change (cechDeRhamBicomplex sX U).totD (m + n) (cechCup sX U m n x0 y0) = 0
            have hx : (cechDeRhamBicomplex sX U).totD m x0 = 0 := x.2
            have hy : (cechDeRhamBicomplex sX U).totD n y0 = 0 := y.2
            rw [cechCup_totD, hx, hy, map_zero, LinearMap.zero_apply, map_zero, map_zero,
                smul_zero, add_zero])
      map_add' := fun y₁ y₂ => by
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add (cechCup sX U m n x.1) y₁.1 y₂.1
      map_smul' := fun r y => by
        change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smul (cechCup sX U m n x.1) r y.1 }
    (fun y hy => LinearMap.mem_ker.mpr (cechCupH_right_ker sX U m n x y hy))

private lemma cechCupH_left_ker (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamComplex sX U).cycles (Int.ofNat m))
    (hx : x ∈ (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat m)) :
    cechCupH_right sX U m n x = 0 := by
  refine LinearMap.ext fun ycls => ?_
  induction ycls using Submodule.Quotient.induction_on with | H y =>
  change Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  cases m with
  | zero =>
    obtain ⟨z, hz⟩ := hx
    have hz0 : z = PUnit.unit := rfl
    subst hz0
    let x0 : (cechDeRhamBicomplex sX U).totObj 0 := x.1
    let y0 : (cechDeRhamBicomplex sX U).totObj n := y.1
    have hx0 : x0 = 0 := by
      have h0 : (cechDeRhamComplex sX U).dEq (sub_add_cancel (0 : ℤ) 1) PUnit.unit = 0 := rfl
      rw [h0] at hz; exact hz.symm
    have hc0 : cechCup sX U 0 n x0 y0 = 0 := by rw [hx0, map_zero, LinearMap.zero_apply]
    have hcyc : (⟨cechCup sX U 0 n x0 y0, by
        change (cechDeRhamBicomplex sX U).totD (0 + n) (cechCup sX U 0 n x0 y0) = 0
        rw [hc0, map_zero]⟩ : (cechDeRhamComplex sX U).cycles (Int.ofNat (0 + n))) = 0 :=
      Subtype.ext hc0
    change (⟨cechCup sX U 0 n x0 y0, _⟩ :
        (cechDeRhamComplex sX U).cycles (Int.ofNat (0 + n))) ∈
      (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (0 + n))
    rw [hcyc]
    exact Submodule.zero_mem _
  | succ m' =>
    obtain ⟨x', hx'⟩ :=
      (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sX U) m' x.1).mp hx
    let x0 : (cechDeRhamBicomplex sX U).totObj (m' + 1) := x.1
    let y0 : (cechDeRhamBicomplex sX U).totObj n := y.1
    let x'0 : (cechDeRhamBicomplex sX U).totObj m' := x'
    change (cechDeRhamBicomplex sX U).totD m' x'0 = x0 at hx'
    have hstep : m' + 1 + n = (m' + n) + 1 := Nat.succ_add m' n
    have hmem : totObjCast sX U hstep (cechCup sX U (m' + 1) n x0 y0) ∈
        (cechDeRhamComplex sX U).boundaries (Int.ofNat ((m' + n) + 1)) := by
      refine (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sX U) (m' + n) _).mpr
        ⟨cechCup sX U m' n x'0 y0, ?_⟩
      change (cechDeRhamBicomplex sX U).totD (m' + n) (cechCup sX U m' n x'0 y0) =
        totObjCast sX U hstep (cechCup sX U (m' + 1) n x0 y0)
      have hy : (cechDeRhamBicomplex sX U).totD n y0 = 0 := y.2
      rw [cechCup_totD, hy, map_zero, smul_zero, add_zero, hx']
    have htr : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
        (w : (cechDeRhamBicomplex sX U).totObj k₁),
        totObjCast sX U hk w ∈ (cechDeRhamComplex sX U).boundaries (Int.ofNat k₂) →
        w ∈ (cechDeRhamComplex sX U).boundaries (Int.ofNat k₁) := by
      intro k₁ k₂ hk w hw; subst hk; exact hw
    exact htr (m' + 1 + n) ((m' + n) + 1) hstep (cechCup sX U (m' + 1) n x0 y0) hmem

/-- Bilinear cup product on Čech–de Rham cohomology `H^m(C(U)) →ₗ[K] H^n(C(U)) →ₗ[K] H^{m+n}(C(U))`. -/
def cechCupH (U : FinAffineCover X) (m n : ℕ) :
    (cechDeRhamComplex sX U).H (Int.ofNat m) →ₗ[K]
      (cechDeRhamComplex sX U).H (Int.ofNat n) →ₗ[K]
        (cechDeRhamComplex sX U).H (Int.ofNat (m + n)) :=
  Submodule.liftQ _
    { toFun := cechCupH_right sX U m n
      map_add' := fun x₁ x₂ => by
        refine LinearMap.ext fun ycls => ?_
        induction ycls using Submodule.Quotient.induction_on with | H y =>
        change Submodule.Quotient.mk (p := (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + n))) _ =
          Submodule.Quotient.mk (p := (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + n))) _ +
          Submodule.Quotient.mk (p := (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + n))) _
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext
        exact LinearMap.congr_fun (map_add (cechCup sX U m n) x₁.1 x₂.1) y.1
      map_smul' := fun r x => by
        refine LinearMap.ext fun ycls => ?_
        induction ycls using Submodule.Quotient.induction_on with | H y =>
        simp only [LinearMap.smul_apply, RingHom.id_apply]
        change Submodule.Quotient.mk (p := (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + n))) _ =
          r • Submodule.Quotient.mk (p := (cechDeRhamComplex sX U).boundariesInCycles (Int.ofNat (m + n))) _
        rw [← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        exact LinearMap.congr_fun (map_smul (cechCup sX U m n) r x.1) y.1 }
    (fun x hx => LinearMap.mem_ker.mpr (cechCupH_left_ker sX U m n x hx))

lemma cechCupH_mkH (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) (hx : (cechDeRhamBicomplex sX U).totD m x = 0)
    (y : (cechDeRhamBicomplex sX U).totObj n) (hy : (cechDeRhamBicomplex sX U).totD n y = 0) :
    cechCupH sX U m n
        (KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat m) x hx)
        (KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat n) y hy) =
      KComplex.mkH (cechDeRhamComplex sX U) (Int.ofNat (m + n)) (cechCup sX U m n x y) (by
        change (cechDeRhamBicomplex sX U).totD (m + n) (cechCup sX U m n x y) = 0
        rw [cechCup_totD, hx, hy, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero,
            add_zero]) :=
  rfl

lemma cechCupH_pullback {Y : Scheme.{u}} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (U : FinAffineCover X) (V : FinAffineCover Y)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i))
    (m n : ℕ) (x : (cechDeRhamComplex sY V).H (Int.ofNat m))
    (y : (cechDeRhamComplex sY V).H (Int.ofNat n)) :
    (pullbackChainMap hf U V ρ hρ).mapH (Int.ofNat (m + n)) (cechCupH sY V m n x y) =
      cechCupH sX U m n
        ((pullbackChainMap hf U V ρ hρ).mapH (Int.ofNat m) x)
        ((pullbackChainMap hf U V ρ hρ).mapH (Int.ofNat n) y) := by
  induction x using Submodule.Quotient.induction_on with | H x =>
  induction y using Submodule.Quotient.induction_on with | H y =>
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1; apply Subtype.ext
  exact cechCup_pullback sX hf U V ρ hρ m n x.1 y.1

/-- Canonical cup product on `H_dR sX hX` (independent of cover!). -/
def H_dR_cup [X.IsSeparated] (hX : Nonempty (FinAffineCover X)) (m n : ℕ) :
    H_dR sX hX (Int.ofNat m) →ₗ[K] H_dR sX hX (Int.ofNat n) →ₗ[K]
      H_dR sX hX (Int.ofNat (m + n)) :=
  cechCupH sX (Classical.choice hX) m n

private lemma coverIso_H_dR_equiv [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (U W : FinAffineCover X) (n : ℤ) (z : (cechDeRhamComplex sX U).H n) :
    coverIso sX (Classical.choice hX) W n (H_dR_equiv sX hX U n z) = coverIso sX U W n z := by
  rw [H_dR_equiv]
  exact LinearEquiv.congr_fun (coverIso_trans sX U (Classical.choice hX) W n) z

/-- `H_dR_cup` agrees with `cechCupH` on ANY finite affine cover `U` of `X`! -/
lemma H_dR_cup_eq_cechCupH [X.IsSeparated] (hX : Nonempty (FinAffineCover X))
    (U : FinAffineCover X) (m n : ℕ)
    (x : H_dR sX hX (Int.ofNat m)) (y : H_dR sX hX (Int.ofNat n)) :
    H_dR_cup sX hX m n x y =
      H_dR_equiv sX hX U (Int.ofNat (m + n))
        (cechCupH sX U m n
          ((H_dR_equiv sX hX U (Int.ofNat m)).symm x)
          ((H_dR_equiv sX hX U (Int.ofNat n)).symm y)) := by
  let W := (Classical.choice hX).interCover U
  have h1 := cechCupH_pullback sX (f := 𝟙 X) (Category.id_comp sX) W (Classical.choice hX)
    ((Classical.choice hX).interCoverLeft U) ((Classical.choice hX).interCoverLeft_le U) m n x y
  have h2 := cechCupH_pullback sX (f := 𝟙 X) (Category.id_comp sX) W U
    ((Classical.choice hX).interCoverRight U) ((Classical.choice hX).interCoverRight_le U) m n
    ((H_dR_equiv sX hX U (Int.ofNat m)).symm x)
    ((H_dR_equiv sX hX U (Int.ofNat n)).symm y)
  change (refinementMap sX (Classical.choice hX) W
        ((Classical.choice hX).interCoverLeft U) ((Classical.choice hX).interCoverLeft_le U)).mapH _
      (cechCupH sX (Classical.choice hX) m n x y) =
    cechCupH sX W m n
      ((refinementMap sX (Classical.choice hX) W
          ((Classical.choice hX).interCoverLeft U) ((Classical.choice hX).interCoverLeft_le U)).mapH _ x)
      ((refinementMap sX (Classical.choice hX) W
          ((Classical.choice hX).interCoverLeft U) ((Classical.choice hX).interCoverLeft_le U)).mapH _ y) at h1
  change (refinementMap sX U W
        ((Classical.choice hX).interCoverRight U) ((Classical.choice hX).interCoverRight_le U)).mapH _
      (cechCupH sX U m n _ _) =
    cechCupH sX W m n
      ((refinementMap sX U W
          ((Classical.choice hX).interCoverRight U) ((Classical.choice hX).interCoverRight_le U)).mapH _ _)
      ((refinementMap sX U W
          ((Classical.choice hX).interCoverRight U) ((Classical.choice hX).interCoverRight_le U)).mapH _ _) at h2
  simp only [refinementMap_mapH_eq_coverIso, LinearEquiv.coe_coe] at h1 h2
  apply (coverIso sX (Classical.choice hX) W (Int.ofNat (m + n))).injective
  have hx : coverIso sX U W (Int.ofNat m) ((H_dR_equiv sX hX U (Int.ofNat m)).symm x) =
      coverIso sX (Classical.choice hX) W (Int.ofNat m) x := by
    rw [← coverIso_H_dR_equiv, LinearEquiv.apply_symm_apply]
  have hy : coverIso sX U W (Int.ofNat n) ((H_dR_equiv sX hX U (Int.ofNat n)).symm y) =
      coverIso sX (Classical.choice hX) W (Int.ofNat n) y := by
    rw [← coverIso_H_dR_equiv, LinearEquiv.apply_symm_apply]
  change coverIso sX (Classical.choice hX) W (Int.ofNat (m + n))
      (cechCupH sX (Classical.choice hX) m n x y) =
    coverIso sX (Classical.choice hX) W (Int.ofNat (m + n))
      (H_dR_equiv sX hX U (Int.ofNat (m + n))
        (cechCupH sX U m n
          ((H_dR_equiv sX hX U (Int.ofNat m)).symm x)
          ((H_dR_equiv sX hX U (Int.ofNat n)).symm y)))
  rw [coverIso_H_dR_equiv]
  exact h1.trans ((congrArg₂ (fun a b => cechCupH sX W m n a b) hx.symm hy.symm).trans h2.symm)

/-- Pullback respects cup products: `f^*(x ⌣ y) = f^*(x) ⌣ f^*(y)`! -/
lemma H_dR_pullback_cup {Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (m n : ℕ) (x : H_dR sY hY (Int.ofNat m)) (y : H_dR sY hY (Int.ofNat n)) :
    H_dR_pullback hf hX hY (Int.ofNat (m + n)) (H_dR_cup sY hY m n x y) =
      H_dR_cup sX hX m n
        (H_dR_pullback hf hX hY (Int.ofNat m) x)
        (H_dR_pullback hf hX hY (Int.ofNat n) y) := by
  let V := Classical.choice hY
  obtain ⟨U, ρ, hρ⟩ := FinAffineCover.exists_refining_preimage hX f V
  rw [H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ (Int.ofNat (m + n)),
      H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ (Int.ofNat m),
      H_dR_pullback_eq_pullbackChainMap hf hX hY U V ρ hρ (Int.ofNat n),
      H_dR_cup_eq_cechCupH sX hX U m n, H_dR_cup_eq_cechCupH sY hY V m n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  exact cechCupH_pullback sX hf U V ρ hρ m n _ _

end CupProductH

end HodgeComputer.CechDeRham


