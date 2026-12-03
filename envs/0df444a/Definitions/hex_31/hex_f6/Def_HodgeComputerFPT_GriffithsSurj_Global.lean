-- Prove2me | Definitions.hex_31.hex_f6.Def_HodgeComputerFPT_GriffithsSurj_Global
-- name    : HodgeComputerFPT_GriffithsSurj_Global
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:37:24.46759+00:00
-- url     : https://prove2.me/theorems/31f667e1-aded-5eb3-9446-c941e5b87c02
-- title:
--   HodgeComputer definitions: GriffithsSurj Global
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GriffithsSurj_Global` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGriffithsSurj.lean

import Definitions.hex_e0.hex_d3.Def_HodgeComputerFPT_GriffithsSurj_EulerAPI
import Theorems.hex_cb.hex_3b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_vanishing
import Theorems.hex_5a.hex_91.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_surj_rat
import Definitions.hex_f9.hex_33.Def_HodgeComputerFPT_CyclicHomotopyAPI
import Definitions.hex_25.hex_d0.Def_HodgeComputerFPT_ResidueLawAPI

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section EulerFinalAPI

variable {K : Type u} [Field K] [CharZero K]
variable (H : Poly4 K) (hH : H.IsHomogeneous 6)

theorem eulerTwisted_H_subsingleton_of_ne_three (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    {n : ℤ} (hn : n ≠ 3) :
    Subsingleton ((eulerTwistedComplex H hH).H n) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_vanishing.{u}.eulerTwisted_H_subsingleton_of_ne_three H hH D hpow hn

theorem griffiths_surj_S0_S6_S12 (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    (c : (eulerTwistedComplex H hH).H 3) :
    ∃ (P₀ P₁ P₂ : Poly4 K),
      P₀.IsHomogeneous 0 ∧ P₁.IsHomogeneous 6 ∧ P₂.IsHomogeneous 12 ∧
      c = griffithsSymbolMap H hH (symbol K H 0 P₀ + symbol K H 1 P₁ + symbol K H 2 P₂) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_surj_rat.{u}.griffiths_surj_S0_S6_S12 H hH D hpow c

theorem griffiths_surj_S6_S12_odd (hHeven : sigmaPoly K H = H) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    {c : (eulerTwistedComplex H hH).H 3} (hc : c ∈ sigmaOddH3 H hH hHeven) :
    ∃ (P₁ P₂ : Poly4 K),
      P₁.IsHomogeneous 6 ∧ sigmaPoly K P₁ = -P₁ ∧
      P₂.IsHomogeneous 12 ∧ sigmaPoly K P₂ = -P₂ ∧
      c = griffithsSymbolMap H hH (symbol K H 1 P₁ + symbol K H 2 P₂) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_surj_rat.{u}.griffiths_surj_S6_S12_odd H hH hHeven D hpow hc

theorem griffiths_surj_of_span_B6_B12 (hHeven : sigmaPoly K H = H) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range fun i => MvPolynomial.pderiv i H))
    (hB6 : ∀ P : Poly4 K, P.IsHomogeneous 6 → sigmaPoly K P = -P →
      P ∈ Submodule.span K (Set.range fun i : Fin 32 => mon K (B6 i)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars K)
    (hB12 : ∀ P : Poly4 K, P.IsHomogeneous 12 → sigmaPoly K P = -P →
      P ∈ Submodule.span K (Set.range fun j : Fin 16 => mon K (B12 j)) ⊔
        (Ideal.span (Set.range fun i : Fin 4 => MvPolynomial.pderiv i H)).restrictScalars K)
    {c : (eulerTwistedComplex H hH).H 3} (hc : c ∈ sigmaOddH3 H hH hHeven) :
    ∃ v : Label → K, griffithsSymbolMap H hH (vectorRealize H v) = c :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_surj_rat.{u}.griffiths_surj_of_span_B6_B12 H hH hHeven D hpow hB6 hB12 hc

theorem eulerH3ToRationalQuot_comp_vectorRealize (hH_ne : H ≠ 0) (v : Label → K) :
    eulerH3ToRationalQuot H hH hH_ne (griffithsSymbolMap H hH (vectorRealize H v)) =
      rationalRealize H hH_ne (vectorRealize H v) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_surj_rat.{u}.eulerH3ToRationalQuot_comp_vectorRealize H hH hH_ne v

theorem ker_griffithsVector_le_frameKernel (hH_ne : H ≠ 0) :
    LinearMap.ker ((griffithsSymbolMap H hH).comp (vectorRealize H)) ≤ frameKernel H hH_ne :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_surj_rat.{u}.ker_griffithsVector_le_frameKernel H hH hH_ne

end EulerFinalAPI

section GlobalOpenDefs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

omit [CharZero K] in
/-- `sigmaPoly K` and `sigmaP3Poly K` are equal on every polynomial in `K[x₀,x₁,x₂,x₃]`. -/
lemma sigmaPoly_eq_sigmaP3Poly (P : Poly4 K) : sigmaPoly K P = sigmaP3Poly K P := by
  have heq : (sigmaPoly K).toAlgHom = (sigmaP3Poly K).toAlgHom := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [sigmaPoly, sigmaP3Poly]
  exact congrArg (fun φ => φ P) heq

/-- Any smooth sextic `H` is nonzero. -/
lemma smoothSextic_ne_zero (hS : SmoothSextic K H) : H ≠ 0 := by
  intro hH0
  obtain ⟨D, hD⟩ := hS.jac_irrel
  have hmem := hD 0
  have hbot : Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H) = ⊥ := by
    rw [Ideal.span_eq_bot]; rintro _ ⟨j, rfl⟩; simp [hH0]
  rw [hbot, Ideal.mem_bot] at hmem
  have hc := congrArg (fun p : Poly4 K => p.coeff (Finsupp.single 0 D)) hmem
  rw [MvPolynomial.coeff_X_pow, MvPolynomial.coeff_zero] at hc
  exact (one_ne_zero (α := K)) (by simp at hc)

/-- Canonical `K`-algebra isomorphism `ProjSecAway (tkZeroEquiv K H) (ofBase H) ≃ₐ[K] Sec (sT) (openTH)`. -/
def openTHAwayEquiv (hH : H.IsHomogeneous 6) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H H) ≃ₐ[K]
      Sec (sT K H hH) (openTH hH) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  (projBasicOpenSecEquiv (tkZeroEquiv K H)
    ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) (by omega)).trans
    (secEquivOfEq (sT K H hH) (openTH_eq_basicOpen hH).symm)

/-- Canonical `K`-algebra inclusion `ProjSecAway (tkZeroEquiv K H) (ofBase H) →ₐ[K] CubicExt (toPolyLoc H H)`. -/
def valToCubicLoc (hH : H.IsHomogeneous 6) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H H) →ₐ[K]
      CubicExt (toPolyLoc H H) := by
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  let fBase : CubicExt H →ₐ[K] CubicExt (toPolyLoc H H) := CubicExt.map (toPolyLoc H)
  have hHu : IsUnit (fBase (ofBaseGraded K H H)) := by
    have h1 : fBase (ofBaseGraded K H H) = CubicExt.ofBase (K := K) (h := toPolyLoc H H) (toPolyLoc H H) := by
      apply CubicExt.ext <;> simp [fBase, CubicExt.map, ofBaseGraded, CubicExt.ofBase]
    rw [h1]
    exact (isUnit_toPolyLoc_H H).map (CubicExt.ofBase (K := K) (h := toPolyLoc H H))
  let liftH : Localization.Away (ofBaseGraded K H H) →ₐ[K] CubicExt (toPolyLoc H H) :=
    { toRingHom := IsLocalization.Away.lift (ofBaseGraded K H H) hHu
      commutes' := fun c => by
        change IsLocalization.Away.lift (ofBaseGraded K H H) hHu
            (algebraMap (CubicExt H) _ (algebraMap K (CubicExt H) c)) = _
        rw [IsLocalization.Away.lift_eq]
        exact fBase.commutes c }
  exact liftH.comp
    { toRingHom := ProjSecAway.valHom (tkZeroEquiv K H) (ofBaseGraded K H H)
      commutes' := fun _ => rfl }

/-- Canonical `K`-algebra hom `Sec (sT) (openTH) →ₐ[K] CubicExt (toPolyLoc H H)`. -/
def openTHToCubicLoc (hH : H.IsHomogeneous 6) :
    Sec (sT K H hH) (openTH hH) →ₐ[K] CubicExt (toPolyLoc H H) :=
  letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  (valToCubicLoc hH).comp (openTHAwayEquiv hH).symm.toAlgHom

end GlobalOpenDefs

/-- Bundled `valToCubicLoc_mk` and `openTHToCubicLoc_omega` lemmas. -/
structure GriffithsGlobalOpenAProp : Prop where
  valToCubicLoc_mk : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hH : H.IsHomogeneous 6) (n : ℕ) (x : CubicExt H) (hx : x ∈ cyclicGrading K H (n • 6)),
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    valToCubicLoc hH
        (HomogeneousLocalization.Away.mk (cyclicGrading K H)
          ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) n x hx) =
      ⟨(invH H) ^ n * toPolyLoc H x.p0, (invH H) ^ n * toPolyLoc H x.p1, (invH H) ^ n * toPolyLoc H x.p2⟩
  openTHToCubicLoc_omega : ∀ {K : Type u} [Field K] [CharZero K] {H : Poly4 K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0),
    (openTHToCubicLoc hS.isHomog).comp (omegaOpenTHAlg hS ζ hζ) =
      (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp (openTHToCubicLoc hS.isHomog)

end FptGriffithsSurj


