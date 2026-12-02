-- Prove2me | Definitions.hex_fe.hex_0b.Def_HodgeComputerFPT_GriffithsSurj_SigmaComplex
-- name    : HodgeComputerFPT_GriffithsSurj_SigmaComplex
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:22:17.3396+00:00
-- url     : https://prove2.me/theorems/fe0ba6bc-518f-57e8-8290-d3ea9175a3bd
-- title:
--   HodgeComputer definitions: GriffithsSurj SigmaComplex
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_SigmaComplex` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_35.hex_8d.Def_HodgeComputerFPT_GriffithsSurj_Complex

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section SigmaComplexDefs

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

private def eulerProjFun : (p : ℕ) → ↥(wtNegTwoSub H hH p) →ₗ[K] ↥(eulerSub H hH p)
  | 0 =>
    { toFun := fun ω => ⟨ω, interiorContraction_mem_exteriorPower_zero (eulerCoordH H) ω.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | p + 1 =>
    { toFun := fun ω =>
        let iω : wtNegTwoSub H hH p :=
          ⟨⟨eulerContrH H ω.1.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.1.2⟩,
           eulerContrH_mem_wtNegTwoSub H hH ω.2⟩
        let kiω : wtNegTwoSub H hH (p + 1) :=
          ⟨⟨kappaH H iω.1.1, kappaH_mem_exteriorPower H iω.1.2⟩,
           kappaH_mem_wtNegTwoSub H hH iω.2⟩
        ⟨ω - kiω, by
          change eulerContrH H (ω.1.1 - kappaH H (eulerContrH H ω.1.1)) = 0
          have h1 := eulerContrH_kappaH_add H hH (eulerContrH H ω.1.1)
          rw [show eulerContrH H (eulerContrH H ω.1.1) = 0 from
                interiorContraction_comp_self (eulerCoordH H) ω.1.1,
              map_zero, add_zero] at h1
          rw [map_sub, h1, sub_self]⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (Subtype.ext (by
        change (x.1.1 + y.1.1) - kappaH H (eulerContrH H (x.1.1 + y.1.1)) =
          (x.1.1 - kappaH H (eulerContrH H x.1.1)) + (y.1.1 - kappaH H (eulerContrH H y.1.1))
        rw [map_add, map_add]; abel)))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (Subtype.ext (by
        change c • x.1.1 - kappaH H (eulerContrH H (c • x.1.1)) =
          c • (x.1.1 - kappaH H (eulerContrH H x.1.1))
        rw [← algebraMap_smul (PolyLoc H) c, map_smul, map_smul, smul_sub]
        simp only [algebraMap_smul]))) }

private lemma eulerProjFun_comm : (p : ℕ) →
    (eulerTwistedDiff H hH p).comp (eulerProjFun H hH p) =
      (eulerProjFun H hH (p + 1)).comp (twistedWtNegTwoDiff H hH p)
  | 0 => LinearMap.ext fun ω => Subtype.ext (Subtype.ext (Subtype.ext (by
      change (twistedDiff (isUnit_toPolyLoc_H H) 0 ω.1).1 =
        (twistedDiff (isUnit_toPolyLoc_H H) 0 ω.1).1 -
          kappaH H (eulerContrH H (twistedDiff (isUnit_toPolyLoc_H H) 0 ω.1).1)
      rw [eulerContrH_twistedDiff_zero H hH ω.2, map_zero, sub_zero])))
  | p + 1 => LinearMap.ext fun ω => Subtype.ext (Subtype.ext (Subtype.ext (by
      let dω := (twistedDiff (isUnit_toPolyLoc_H H) (p + 1) ω.1).1
      let iω : deRhamModule K (PolyLoc H) p :=
        ⟨eulerContrH H ω.1.1, interiorContraction_mem_exteriorPower (eulerCoordH H) ω.1.2⟩
      let diω := (twistedDiff (isUnit_toPolyLoc_H H) p iω).1
      change (twistedDiff (isUnit_toPolyLoc_H H) (p + 1)
          (ω.1 - ⟨kappaH H iω.1, kappaH_mem_exteriorPower H iω.2⟩)).1 =
        dω - kappaH H (eulerContrH H dω)
      rw [map_sub]
      change dω - (deRhamTotalDiff K (PolyLoc H) (kappaH H iω.1) +
          (3 : K)⁻¹ • ((invH H • ExteriorAlgebra.ι (PolyLoc H) (KaehlerDifferential.D K (PolyLoc H) (toPolyLoc H H))) * kappaH H iω.1)) =
        dω - kappaH H (eulerContrH H dω)
      rw [twistedDiff_kappaH_total H iω.1]
      have hanti : eulerContrH H dω = -diω := eq_neg_of_add_eq_zero_left (eulerContrH_twistedDiff_add H hH ω.2)
      rw [hanti, map_neg]
      rfl)))

/-- Explicit chain retraction `π_E : C• → E•` defined by `γ ↦ γ - κ(ι_E γ)`! -/
def eulerProjChainMap : KChainMap (twistedWtNegTwoComplex H hH) (eulerTwistedComplex H hH) where
  f n := match n with
    | Int.ofNat p => eulerProjFun H hH p
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => eulerProjFun_comm H hH p
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

lemma eulerProj_comp_eulerIncl :
    (eulerProjChainMap H hH).comp (eulerInclChainMap H hH) = KChainMap.id _ := by
  apply KChainMap.ext; intro n
  cases n with
  | negSucc _ => ext _; rfl
  | ofNat p =>
    cases p with
    | zero => ext _; rfl
    | succ p' =>
      ext ω
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      change ω.1.1.1 - kappaH H (eulerContrH H ω.1.1.1) = ω.1.1.1
      rw [ω.2, map_zero, sub_zero]

private def sigmaWtNegTwoFun (hHeven : sigmaPoly K H = H) (p : ℕ) :
    ↥(wtNegTwoSub H hH p) →ₗ[K] ↥(wtNegTwoSub H hH p) where
  toFun ω :=
    ⟨deRhamMap (sigmaPolyLoc H hHeven).toAlgHom p ω.1, by
      obtain ⟨k, β, hβ, h1⟩ := ω.2
      refine ⟨k, deRhamMap (sigmaPoly K).toAlgHom p β,
        deRhamAlgMap_sigmaPoly_mem_weight hβ, ?_⟩
      change deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom ω.1.1 =
        (invH H) ^ k • deRhamAlgMap (toPolyLoc H) (deRhamAlgMap (sigmaPoly K).toAlgHom β.1)
      rw [h1, Algebra.smul_def, map_mul, deRhamAlgMap_algebraMap, AlgEquiv.coe_toAlgHom,
          map_pow, sigmaPolyLoc_invH, ← Algebra.smul_def]
      congr 1
      change ((deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom).comp (deRhamAlgMap (toPolyLoc H))) β.1 =
        ((deRhamAlgMap (toPolyLoc H)).comp (deRhamAlgMap (sigmaPoly K).toAlgHom)) β.1
      rw [← deRhamAlgMap_comp, ← deRhamAlgMap_comp]
      exact congrArg (fun φ => deRhamAlgMap φ β.1) (AlgHom.ext fun P => sigmaPolyLoc_toPolyLoc H hHeven P)⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

omit [CharZero K] in
private lemma deRhamAlgMap_twistedDiff_of_fix {L : Type u} [CommRing L] [Algebra K L]
    (φ : L →ₐ[K] L) (t h : L) (ht : φ t = t) (hh : φ h = h) (x : DeRhamAlg K L) :
    deRhamTotalDiff K L (deRhamAlgMap φ x) +
      (3 : K)⁻¹ • ((t • ExteriorAlgebra.ι L (KaehlerDifferential.D K L h)) * deRhamAlgMap φ x) =
    deRhamAlgMap φ (deRhamTotalDiff K L x +
      (3 : K)⁻¹ • ((t • ExteriorAlgebra.ι L (KaehlerDifferential.D K L h)) * x)) := by
  rw [map_add, map_smul, map_mul, deRhamAlgMap_totalDiff, Algebra.smul_def t,
      map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ι, kaehlerMap_D, ht, hh, ← Algebra.smul_def]

private lemma sigmaWtNegTwoFun_comm (hHeven : sigmaPoly K H = H) (p : ℕ) :
    (twistedWtNegTwoDiff H hH p).comp (sigmaWtNegTwoFun H hH hHeven p) =
      (sigmaWtNegTwoFun H hH hHeven (p + 1)).comp (twistedWtNegTwoDiff H hH p) :=
  LinearMap.ext fun ω => Subtype.ext (Subtype.ext (
    deRhamAlgMap_twistedDiff_of_fix (sigmaPolyLoc H hHeven).toAlgHom (invH H) (toPolyLoc H H)
      (sigmaPolyLoc_invH H hHeven)
      ((sigmaPolyLoc_toPolyLoc H hHeven H).trans (congrArg (toPolyLoc H) hHeven)) ω.1.1))

/-- Induced `σ`-chain involution on `twistedWtNegTwoComplex H hH`. -/
def sigmaWtNegTwoChain (hHeven : sigmaPoly K H = H) :
    KChainMap (twistedWtNegTwoComplex H hH) (twistedWtNegTwoComplex H hH) where
  f n := match n with
    | Int.ofNat p => sigmaWtNegTwoFun H hH hHeven p
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => sigmaWtNegTwoFun_comm H hH hHeven p
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        change 0 = _
        symm
        exact Subtype.ext (LinearMap.map_zero _)
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- Induced `σ`-chain involution on `eulerTwistedComplex H hH`. -/
def sigmaEulerChain (hHeven : sigmaPoly K H = H) :
    KChainMap (eulerTwistedComplex H hH) (eulerTwistedComplex H hH) where
  f n := match n with
    | Int.ofNat p =>
      { toFun := fun α =>
          ⟨sigmaWtNegTwoFun H hH hHeven p α.1, by
            change eulerContrH H (deRhamAlgMap (sigmaPolyLoc H hHeven).toAlgHom α.1.1.1) = 0
            rw [eulerContrH_comm_sigmaPolyLoc H hHeven, α.2, map_zero]⟩
        map_add' := fun x y => Subtype.ext (LinearMap.map_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (LinearMap.map_smul _ c x.1) }
    | Int.negSucc _ => 0
  comm n := match n with
    | Int.ofNat p => LinearMap.ext fun α => Subtype.ext
        (LinearMap.congr_fun (sigmaWtNegTwoFun_comm H hH hHeven p) α.1)
    | Int.negSucc 0 => LinearMap.ext fun _ => by
        change 0 = _
        symm
        exact Subtype.ext (Subtype.ext (LinearMap.map_zero _))
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

/-- The `σ`-odd (`-1`-eigenspace) submodule of `H³(E•)` when `σ(H) = H`. -/
def sigmaOddH3 (hHeven : sigmaPoly K H = H) :
    Submodule K ((eulerTwistedComplex H hH).H 3) :=
  LinearMap.ker ((sigmaEulerChain H hH hHeven).mapH 3 + LinearMap.id)

lemma mem_sigmaOddH3_iff (hHeven : sigmaPoly K H = H) (c : (eulerTwistedComplex H hH).H 3) :
    c ∈ sigmaOddH3 H hH hHeven ↔ (sigmaEulerChain H hH hHeven).mapH 3 c = -c := by
  rw [sigmaOddH3, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]

end SigmaComplexDefs

end FptGriffithsSurj


