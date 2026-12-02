-- Prove2me | Definitions.hex_ae.hex_f5.Def_HodgeComputerFPT_NormContactMap_R1Pre
-- name    : HodgeComputerFPT_NormContactMap_R1Pre
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:06:26.413499+00:00
-- url     : https://prove2.me/theorems/aef5e7e4-3f9e-5a22-ac53-ddaa2c153bed
-- title:
--   ## Polynomial Kernel Vector `v_poly` & Nonvanishing Seed Comparison -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NormContactMap_R1Pre` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactMap.lean

import Definitions.hex_5d.hex_71.Def_HodgeComputerFPT_NormContactMap_Dominant
import Theorems.hex_57.hex_72.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactMap_smooth_exist1

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed

namespace FptNormContactMap

theorem genericH_deg65_homog_mem (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 65) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j : Fin 4, (q j).IsHomogeneous (65 - 5)) ∧
      MvPolynomial.monomial e (1 : K) =
        ∑ j : Fin 4, q j * MvPolynomial.pderiv j FptSymbols.genericH :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smooth_exist1.genericH_deg65_homog_mem e he

theorem genericH_smooth {L : Type} [Field L] [Algebra K L] (x : Fin 4 → L)
    (hx : ∀ j : Fin 4, MvPolynomial.eval x (MvPolynomial.map (algebraMap K L) (MvPolynomial.pderiv j FptSymbols.genericH)) = 0) :
    x = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smooth_exist1.genericH_smooth x hx

theorem evalSeedZ_deltaJac_ne_zero : evalSeedZ deltaJac ≠ 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smooth_exist1.evalSeedZ_deltaJac_ne_zero

theorem exists_deltaC0 :
    ∃ δ : ZPoly, evalSeedZ δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : ZPoly →+* B), IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = 21 →
          ∃ q : Fin 8 → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (21 - degs_C0 j)) ∧
            MvPolynomial.monomial e (1 : B) = ∑ j : Fin 8, q j * MvPolynomial.map θ (gensC0ZPoly j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smooth_exist1.exists_deltaC0

theorem exists_deltaArt :
    ∃ δ : ZPoly, evalSeedZ δ ≠ 0 ∧
      ∀ {B : Type} [CommRing B] (θ : ZPoly →+* B), IsUnit (θ δ) →
        ∀ e : Exp, e 0 + e 1 + e 2 + e 3 = 37 →
          ∃ q : Fin 4 → MvPolynomial (Fin 4) B,
            (∀ j, (q j).IsHomogeneous (37 - degs_Art j)) ∧
            MvPolynomial.monomial e (1 : B) = ∑ j : Fin 4, q j * MvPolynomial.map θ (gensArtZPoly j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smooth_exist1.exists_deltaArt

theorem psiJac_mulVec_vPoly : (psiJac zVars).mulVec vPoly = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smooth_exist1.psiJac_mulVec_vPoly

theorem evalSeedZ_vPoly_eq_smul_seedTangentZ :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ j : Fin 45, evalSeedZ (vPoly j) = c * (seedTangentZ j : ℂ) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smooth_exist1.evalSeedZ_vPoly_eq_smul_seedTangentZ

theorem evalSeedZ_testPolyZ_not_mem_artinian :
    MvPolynomial.map evalSeedZ testPolyZ ∉
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.map evalSeedZ (gensArtZPoly j)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_smooth_exist1.evalSeedZ_testPolyZ_not_mem_artinian

def deltaC0 : ZPoly := Classical.choose exists_deltaC0
def deltaArt : ZPoly := Classical.choose exists_deltaArt

theorem evalSeedZ_deltaC0_ne_zero : evalSeedZ deltaC0 ≠ 0 := (Classical.choose_spec exists_deltaC0).1
theorem evalSeedZ_deltaArt_ne_zero : evalSeedZ deltaArt ≠ 0 := (Classical.choose_spec exists_deltaArt).1

theorem deg21_C0_of_unit {B : Type} [CommRing B] (θ : ZPoly →+* B) (hu : IsUnit (θ deltaC0))
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 21) :
    ∃ q : Fin 8 → MvPolynomial (Fin 4) B,
      (∀ j, (q j).IsHomogeneous (21 - degs_C0 j)) ∧
      MvPolynomial.monomial e (1 : B) = ∑ j : Fin 8, q j * MvPolynomial.map θ (gensC0ZPoly j) :=
  (Classical.choose_spec exists_deltaC0).2 θ hu e he

theorem deg37_Art_of_unit {B : Type} [CommRing B] (θ : ZPoly →+* B) (hu : IsUnit (θ deltaArt))
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 37) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) B,
      (∀ j, (q j).IsHomogeneous (37 - degs_Art j)) ∧
      MvPolynomial.monomial e (1 : B) = ∑ j : Fin 4, q j * MvPolynomial.map θ (gensArtZPoly j) :=
  (Classical.choose_spec exists_deltaArt).2 θ hu e he

/-! ### Polynomial Kernel Vector `v_poly` & Nonvanishing Seed Comparison -/

def deltaSeed : ZPoly := deltaJac * deltaC0 * deltaArt

theorem evalSeedZ_deltaSeed_ne_zero : evalSeedZ deltaSeed ≠ 0 := by
  simp only [deltaSeed, map_mul]
  exact mul_ne_zero (mul_ne_zero evalSeedZ_deltaJac_ne_zero evalSeedZ_deltaC0_ne_zero)
    evalSeedZ_deltaArt_ne_zero

theorem deltaSeed_ne_zero : deltaSeed ≠ 0 :=
  fun h0 => evalSeedZ_deltaSeed_ne_zero (by rw [h0, map_zero])

/-- Seed-compatible localization `B₀ = ℂ[z][1 / (deltaJac * deltaC0 * deltaArt)]`, admitting both
the seed evaluation `evalSeedB0 : B₀ →+* ℂ` and the injective inclusion `b0ToR1 : B₀ ↪ R₁`. -/
def B0 : Type := Localization.Away deltaSeed

instance : CommRing B0 := inferInstanceAs (CommRing (Localization.Away deltaSeed))
instance : Algebra ZPoly B0 := inferInstanceAs (Algebra ZPoly (Localization.Away deltaSeed))
instance : IsLocalization.Away deltaSeed B0 :=
  inferInstanceAs (IsLocalization.Away deltaSeed (Localization.Away deltaSeed))
instance : IsDomain B0 :=
  IsLocalization.isDomain_of_le_nonZeroDivisors B0
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr deltaSeed_ne_zero))

/-- Seed evaluation `evalSeedB0 : B₀ →+* ℂ` extending `evalSeedZ`. -/
def evalSeedB0 : B0 →+* ℂ :=
  IsLocalization.Away.lift deltaSeed (g := evalSeedZ) (isUnit_iff_ne_zero.mpr evalSeedZ_deltaSeed_ne_zero)

theorem evalSeedB0_algebraMap (p : ZPoly) :
    evalSeedB0 (algebraMap ZPoly B0 p) = evalSeedZ p :=
  IsLocalization.Away.lift_eq deltaSeed _ p

end FptNormContactMap


