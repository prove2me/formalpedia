-- Prove2me | Definitions.hex_35.hex_8d.Def_HodgeComputerFPT_GriffithsSurj_Complex
-- name    : HodgeComputerFPT_GriffithsSurj_Complex
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:14:43.215679+00:00
-- url     : https://prove2.me/theorems/358dac9e-8b2d-5975-abe9-3cf841c3eb71
-- title:
--   HodgeComputer definitions: GriffithsSurj Complex
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_Complex` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_42.hex_74.Def_HodgeComputerFPT_GriffithsSurj_Euler
import Definitions.hex_a9.hex_a6.Def_HodgeComputerFPT_Symbols
import Theorems.hex_75.hex_65.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_euler_core

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section ComplexDefs

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

lemma locBasis_apply (i : Fin 4) :
    locBasis H i = KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H (MvPolynomial.X i)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.locBasis_apply H i

lemma kaehlerMap_toPolyLoc_polyBasis (i : Fin 4) :
    kaehlerMap (toPolyLoc H) (polyBasis (K := K) i) = locBasis H i :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.kaehlerMap_toPolyLoc_polyBasis H i

lemma deRhamAlgMap_toPolyLoc_injective (hH_ne : H ≠ 0) :
    Function.Injective (deRhamAlgMap (toPolyLoc H)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.deRhamAlgMap_toPolyLoc_injective H hH_ne

lemma eulerContrH_deRhamAlgMap (x : DeRhamAlg K (Poly4 K)) :
    eulerContrH H (deRhamAlgMap (toPolyLoc H) x) = deRhamAlgMap (toPolyLoc H) (eulerContrS x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.eulerContrH_deRhamAlgMap H x

lemma eulerLieH_deRhamAlgMap (x : DeRhamAlg K (Poly4 K)) :
    eulerLieH H (deRhamAlgMap (toPolyLoc H) x) = deRhamAlgMap (toPolyLoc H) (eulerLieS x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.eulerLieH_deRhamAlgMap H x

lemma deRhamTotalDiff_invH_pow (k : ℕ) :
    deRhamTotalDiff K (PolyLoc H) (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k)) =
      -((k : K) • (invH H ^ (k + 1))) •
        ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.deRhamTotalDiff_invH_pow H k

include hH in
lemma eulerLieH_invH_pow (k : ℕ) :
    eulerLieH H (algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k)) =
      (-6 * (k : K)) • algebraMap (PolyLoc H) (DeRhamAlg K (PolyLoc H)) (invH H ^ k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.eulerLieH_invH_pow H hH k

lemma kappaH_mem_exteriorPower {p : ℕ} {α : DeRhamAlg K (PolyLoc H)}
    (hα : α ∈ ⋀[PolyLoc H]^p (KaehlerDifferential K (PolyLoc H))) :
    kappaH H α ∈ ⋀[PolyLoc H]^(p + 1) (KaehlerDifferential K (PolyLoc H)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.kappaH_mem_exteriorPower H hα

include hH in
lemma eulerContrH_kappaH_add (α : DeRhamAlg K (PolyLoc H)) :
    eulerContrH H (kappaH H α) + kappaH H (eulerContrH H α) = α :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.eulerContrH_kappaH_add H hH α

lemma twistedDiff_kappaH_total (α : DeRhamAlg K (PolyLoc H)) :
    (deRhamTotalDiff K (PolyLoc H) (kappaH H α) +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * kappaH H α)) =
    -(kappaH H (deRhamTotalDiff K (PolyLoc H) α +
      (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * α))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.twistedDiff_kappaH_total H α

lemma twistedDiff_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) p}
    (hω : ω ∈ wtNegTwoSub H hH p) :
    twistedDiff (isUnit_toPolyLoc_H H) p ω ∈ wtNegTwoSub H hH (p + 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.twistedDiff_mem_wtNegTwoSub H hH hω

lemma eulerContrH_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) (p + 1)}
    (hω : ω ∈ wtNegTwoSub H hH (p + 1)) :
    (⟨eulerContrH H ω.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.2⟩ :
      deRhamModule K (PolyLoc H) p) ∈ wtNegTwoSub H hH p :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.eulerContrH_mem_wtNegTwoSub H hH hω

lemma kappaH_mem_wtNegTwoSub {p : ℕ} {ω : deRhamModule K (PolyLoc H) p}
    (hω : ω ∈ wtNegTwoSub H hH p) :
    (⟨kappaH H ω.1, kappaH_mem_exteriorPower H ω.2⟩ : deRhamModule K (PolyLoc H) (p + 1)) ∈
      wtNegTwoSub H hH (p + 1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.kappaH_mem_wtNegTwoSub H hH hω

lemma eulerContrH_twistedDiff_add {p : ℕ} {ω : deRhamModule K (PolyLoc H) (p + 1)}
    (hω : ω ∈ wtNegTwoSub H hH (p + 1)) :
    eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) (p + 1) ω).1 +
      (twistedDiff (isUnit_toPolyLoc_H H) p
        ⟨eulerContrH H ω.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.2⟩).1 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.eulerContrH_twistedDiff_add H hH hω

lemma eulerContrH_twistedDiff_zero {ω : deRhamModule K (PolyLoc H) 0}
    (hω : ω ∈ wtNegTwoSub H hH 0) :
    eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) 0 ω).1 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.eulerContrH_twistedDiff_zero H hH hω

lemma exteriorPower_loc_eq_zero_of_gt_four {p : ℕ} (hp : 4 < p)
    (ω : deRhamModule K (PolyLoc H) p) : ω = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.exteriorPower_loc_eq_zero_of_gt_four H hp ω

lemma eulerSub_subsingleton_of_ge_four {p : ℕ} (hp : 4 ≤ p) :
    Subsingleton (eulerSub H hH p) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.eulerSub_subsingleton_of_ge_four H hH hp

lemma eulerContrH_comm_sigmaPolyLoc (hHeven : sigmaPoly K H = H) (x : DeRhamAlg K (PolyLoc H)) :
    eulerContrH H (deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom x) =
      deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom (eulerContrH H x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_euler_core.{u}.eulerContrH_comm_sigmaPolyLoc H hHeven x

/-- Differential on `wtNegTwoSub H hH`. -/
def twistedWtNegTwoDiff (p : ℕ) :
    ↥(wtNegTwoSub H hH p) →ₗ[K] ↥(wtNegTwoSub H hH (p + 1)) :=
  (twistedDiff (isUnit_toPolyLoc_H H) p).restrict
    (fun _ hx => twistedDiff_mem_wtNegTwoSub H hH hx)

lemma twistedWtNegTwoDiff_comp (p : ℕ) :
    (twistedWtNegTwoDiff H hH (p + 1)).comp (twistedWtNegTwoDiff H hH p) = 0 :=
  LinearMap.ext fun ω => Subtype.ext (by
    exact LinearMap.congr_fun (twistedDiff_comp_eq_zero (isUnit_toPolyLoc_H H) p) ω.1)

/-- **Full Weight `-2` Twisted Complex `C• = (Ω•_{S_H/K, wt=-2}, ∇_{1/3})`.** -/
abbrev twistedWtNegTwoComplex : KComplex.{u, u} K :=
  KComplex.ofNat
    (fun p => ↥(wtNegTwoSub H hH p))
    (twistedWtNegTwoDiff H hH)
    (twistedWtNegTwoDiff_comp H hH)

lemma twistedDiff_mem_eulerSub {p : ℕ} {ω : wtNegTwoSub H hH p}
    (hω : ω ∈ eulerSub H hH p) :
    twistedWtNegTwoDiff H hH p ω ∈ eulerSub H hH (p + 1) := by
  cases p with
  | zero => exact eulerContrH_twistedDiff_zero H hH ω.2
  | succ p' =>
    have hadd := eulerContrH_twistedDiff_add H hH ω.2
    have h0 : (⟨eulerContrH H ω.1.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.1.2⟩ :
        deRhamModule K (PolyLoc H) p') = 0 := Subtype.ext hω
    rw [h0, map_zero] at hadd
    change eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) (p' + 1) ω.1).1 = 0
    simpa using hadd

/-- Differential on `eulerSub H hH`. -/
def eulerTwistedDiff (p : ℕ) :
    ↥(eulerSub H hH p) →ₗ[K] ↥(eulerSub H hH (p + 1)) where
  toFun ω :=
    ⟨⟨twistedDiff (isUnit_toPolyLoc_H H) p ω.1.1, twistedDiff_mem_wtNegTwoSub H hH ω.1.2⟩,
     twistedDiff_mem_eulerSub H hH ω.2⟩
  map_add' x y := Subtype.ext (Subtype.ext (map_add _ x.1.1 y.1.1))
  map_smul' c x := Subtype.ext (Subtype.ext (map_smul _ c x.1.1))

lemma eulerTwistedDiff_comp (p : ℕ) :
    (eulerTwistedDiff H hH (p + 1)).comp (eulerTwistedDiff H hH p) = 0 :=
  LinearMap.ext fun ω => Subtype.ext (Subtype.ext (by
    exact LinearMap.congr_fun (twistedDiff_comp_eq_zero (isUnit_toPolyLoc_H H) p) ω.1.1))

/-- **The Euler Twisted Complex `E• = (Ω•_{S_H/K, wt=-2, ι_E=0}, ∇_{1/3})`.** -/
abbrev eulerTwistedComplex : KComplex.{u, u} K :=
  KComplex.ofNat
    (fun p => ↥(eulerSub H hH p))
    (eulerTwistedDiff H hH)
    (eulerTwistedDiff_comp H hH)

/-- Canonical inclusion chain map `E• ↪ C•`. -/
def eulerInclChainMap : KChainMap (eulerTwistedComplex H hH) (twistedWtNegTwoComplex H hH) where
  f n := match n with
    | Int.ofNat p => (eulerSub H hH p).subtype
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat _ => LinearMap.ext fun _ => rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- **Top-Degree Isomorphism `κ : E³ ≃ₗ[K] C⁴`** with inverse `ι_E : C⁴ → E³`! -/
def kappaTopEquiv : eulerSub H hH 3 ≃ₗ[K] wtNegTwoSub H hH 4 where
  toFun α := ⟨⟨kappaH H α.1.1.1, kappaH_mem_exteriorPower H α.1.1.2⟩,
    kappaH_mem_wtNegTwoSub H hH α.1.2⟩
  invFun γ :=
    ⟨⟨⟨eulerContrH H γ.1.1, interiorContraction_mem_exteriorPower (eulerCoordH H) γ.1.2⟩,
      eulerContrH_mem_wtNegTwoSub H hH γ.2⟩,
     interiorContraction_comp_self (eulerCoordH H) γ.1.1⟩
  left_inv α := Subtype.ext (Subtype.ext (Subtype.ext (by
    change eulerContrH H (kappaH H α.1.1.1) = α.1.1.1
    have h1 := eulerContrH_kappaH_add H hH α.1.1.1
    have h0 : kappaH H (eulerContrH H α.1.1.1) = 0 := (congrArg (kappaH H) α.2).trans (map_zero _)
    have hres := (add_zero _).symm.trans ((congrArg (eulerContrH H (kappaH H α.1.1.1) + ·) h0.symm).trans h1)
    exact hres)))
  right_inv γ := Subtype.ext (Subtype.ext (by
    change kappaH H (eulerContrH H γ.1.1) = γ.1.1
    have h1 := eulerContrH_kappaH_add H hH γ.1.1
    have hk0 : kappaH H γ.1.1 = 0 :=
      congrArg Subtype.val (exteriorPower_loc_eq_zero_of_gt_four H (by omega)
        ⟨kappaH H γ.1.1, kappaH_mem_exteriorPower H γ.1.2⟩)
    have h0 : eulerContrH H (kappaH H γ.1.1) = 0 := (congrArg (eulerContrH H) hk0).trans (map_zero _)
    have hres := (zero_add _).symm.trans ((congrArg (· + kappaH H (eulerContrH H γ.1.1)) h0.symm).trans h1)
    exact hres))
  map_add' x y := Subtype.ext (Subtype.ext (map_add (kappaH H) x.1.1.1 y.1.1.1))
  map_smul' c x := Subtype.ext (Subtype.ext (by
    change kappaH H (c • x.1.1.1) = c • kappaH H x.1.1.1
    rw [← algebraMap_smul (PolyLoc H) c, map_smul, algebraMap_smul]))

/-- Construct the top-degree form `P / H^{k+1} • ω₄ ∈ wtNegTwoSub H hH 4` from any `P ∈ Poly4 K`
(automatically projecting `P` to homogeneous degree `6k`!). -/
def topPoleForm (k : ℕ) (P : Poly4 K) : wtNegTwoSub H hH 4 :=
  let P' : Poly4 K := homogProjZ K (6 * k) P
  ⟨⟨(invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (P' • (omega4S (K := K)).1),
    Submodule.smul_mem _ _ (deRhamAlgMap_mem_exteriorPower (toPolyLoc H)
      (Submodule.smul_mem _ _ (omega4S (K := K)).2))⟩,
   ⟨k + 1, P' • omega4S (K := K), by
      have hP' : P' ∈ homogSubZ K (6 * ((k + 1 : ℕ) : ℤ) - 2 - (4 : ℕ)) := by
        rw [show 6 * ((k + 1 : ℕ) : ℤ) - 2 - (4 : ℕ) = (6 * k : ℤ) by push_cast; ring]
        exact homogProjZ_mem (6 * k) P
      exact smul_const_mem_polyFormWeight hP' (omega4S_mem_const (K := K)) (omega4S (K := K)).2,
    rfl⟩⟩

lemma topPoleForm_add (k : ℕ) (P Q : Poly4 K) :
    topPoleForm H hH k (P + Q) = topPoleForm H hH k P + topPoleForm H hH k Q := by
  apply Subtype.ext; apply Subtype.ext
  change (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) (P + Q) • (omega4S (K := K)).1) =
    (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) P • (omega4S (K := K)).1) +
    (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) Q • (omega4S (K := K)).1)
  rw [map_add, add_smul, map_add, smul_add]

lemma topPoleForm_smul (k : ℕ) (c : K) (P : Poly4 K) :
    topPoleForm H hH k (c • P) = c • topPoleForm H hH k P := by
  apply Subtype.ext; apply Subtype.ext
  change (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) (c • P) • (omega4S (K := K)).1) =
    c • ((invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (homogProjZ K (6 * k) P • (omega4S (K := K)).1))
  rw [map_smul (homogProjZ K (6 * k)), smul_assoc, map_smul (deRhamAlgMap (toPolyLoc H)), smul_comm]

end ComplexDefs

/-- Bundled boundary-preservation, top-form representation, relation-vanishing, and `topCoeffH` lemmas. -/
structure GriffithsEulerMapsProp : Prop where
  kappaTopEquiv_mem_boundaries : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (α : eulerSub H hH 3),
    (α : (eulerTwistedComplex H hH).obj 3) ∈ (eulerTwistedComplex H hH).boundaries 3 →
    ((kappaTopEquiv H hH α : wtNegTwoSub H hH 4) : (twistedWtNegTwoComplex H hH).obj 4) ∈
      (twistedWtNegTwoComplex H hH).boundaries 4
  kappaTopEquiv_symm_mem_boundaries : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (γ : wtNegTwoSub H hH 4),
    (γ : (twistedWtNegTwoComplex H hH).obj 4) ∈ (twistedWtNegTwoComplex H hH).boundaries 4 →
    (((kappaTopEquiv H hH).symm γ : eulerSub H hH 3) : (eulerTwistedComplex H hH).obj 3) ∈
      (eulerTwistedComplex H hH).boundaries 3
  wtNegTwoSub_top_rep : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (γ : wtNegTwoSub H hH 4),
    ∃ (k : ℕ) (P : Poly4 K), P.IsHomogeneous (6 * k) ∧
      γ.1.1 = (invH H) ^ (k + 1) • deRhamAlgMap (toPolyLoc H) (P • (omega4S (K := K)).1)
  topPoleForm_relGen_mem_boundaries : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (k : ℕ) (i : Fin 4) (Q : Poly4 K),
    (pochhammer23 (k + 1) : K) • topPoleForm H hH (k + 1) (Q * MvPolynomial.pderiv i H) -
      (pochhammer23 k : K) • topPoleForm H hH k (MvPolynomial.pderiv i Q) ∈
    (twistedWtNegTwoComplex H hH).boundaries 4
  topCoeffH_omega4 : ∀ {K : Type u} [Field K] [CharZero K] (H : Poly4 K),
    topCoeffH H (deRhamAlgMap (toPolyLoc H) (omega4S (K := K)).1) = 1
  eulerH3ToRationalQuot_vanish_boundaries : ∀ {K : Type u} [Field K] [CharZero K]
    (H : Poly4 K) (hH : H.IsHomogeneous 6) (hH_ne : H ≠ 0) (γ : wtNegTwoSub H hH 4),
    (γ : (twistedWtNegTwoComplex H hH).obj 4) ∈ (twistedWtNegTwoComplex H hH).boundaries 4 →
    (algebraMap (Poly4 K) (FractionRing (Poly4 K)) H) ^ 2 * locToFrac H hH_ne (topCoeffH H γ.1.1) ∈
      twistedDivRange H

end FptGriffithsSurj


