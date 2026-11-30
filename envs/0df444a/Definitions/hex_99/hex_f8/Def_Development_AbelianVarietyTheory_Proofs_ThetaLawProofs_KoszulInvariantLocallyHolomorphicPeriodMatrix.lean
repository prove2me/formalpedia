-- Prove2me | Definitions.hex_99.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulInvariantLocallyHolomorphicPeriodMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulInvariantLocallyHolomorphicPeriodMatrix
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:15:58.441423+00:00
-- url     : https://prove2.me/theorems/99f8a794-6aa2-59c6-8d25-662e67a7b795
-- title:
--   Koszul Invariant Locally Holomorphic Period Matrix
-- statement:
--   Definitions and structural lemmas for Koszul Invariant Locally Holomorphic Period Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KoszulInvariantLocallyHolomorphicPeriodMatrix.lean

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_9d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLevBasisReal
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableOnCoordOfLinearIndependent
import Definitions.hex_2b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimpleZerosMoveHolomorphically
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnifValueJacZeros
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_d9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevelStatement
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicThetaOfLevelBasisStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZerosStatement
import Definitions.hex_9d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSquareDeterminantComparisonIsAlgClosedStatement
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
namespace GlobalTheory.KeyKa.KaHol
def LevB {g N : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ) (l : ℕ) (Th : Fin N → (Fin g → ℂ) → ℂ) : Prop :=
  (∀ k, IsLevel τ a b l (Th k)) ∧ ∀ F, IsLevel τ a b l F → ∃! c : Fin N → ℂ, ∀ z, F z = ∑ k, c k * Th k z
def SimpleZeros {g d : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (F : Fin g → (Fin g → ℂ) → ℂ) (z : Fin d → Fin g → ℂ) : Prop :=
  (∀ e i, F i (z e) = 0) ∧ (∀ e, (Matrix.of fun i k => fderiv ℂ (F i) (z e) (Pi.single k 1)).det ≠ 0) ∧
    (∀ e e' (m m' : Fin g → ℤ), z e = z e' + ((fun i => (m i : ℂ)) + τ.mulVec (fun i => (m' i : ℂ))) → e = e') ∧
    ∀ y, (∀ i, F i y = 0) → ∃ (e : Fin d) (m m' : Fin g → ℤ),
      y = z e + ((fun i => (m i : ℂ)) + τ.mulVec (fun i => (m' i : ℂ)))
def AnMul {g : ℕ} {N : ℕ → ℕ} (F : Fin g → (Fin g → ℂ) → ℂ) (Th : ∀ j, Fin (N j) → (Fin g → ℂ) → ℂ)
    (m : Fin g → ∀ j j', Matrix (Fin (N j)) (Fin (N j')) ℂ) : Prop :=
  ∀ i j, j < g → ∀ k z, F i z * Th (j + 1) k z = ∑ k', m i j (j + 1) k' k * Th j k' z
def evAn {g d : ℕ} {N : ℕ → ℕ} (Th : ∀ j, Fin (N j) → (Fin g → ℂ) → ℂ) (z : Fin d → Fin g → ℂ) (j : ℕ) :
    Matrix (Fin d) (Fin (N j)) ℂ := Matrix.of fun a k => Th j k (z a)
def jacAn {g d : ℕ} (F : Fin g → (Fin g → ℂ) → ℂ) (z : Fin d → Fin g → ℂ) : ℂ :=
  ∏ e, (Matrix.of fun i k : Fin g => (2 * Real.pi * Complex.I)⁻¹ * fderiv ℂ (F i) (z e) (Pi.single k 1)).det
section Geo
variable {g : ℕ} (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L g)
end Geo
section Zeros
variable (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L x.P.g) {τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ} {a b : Fin x.P.g → ℂ}
  {n d : ℕ} {s : Fin x.P.g → RR x n} {F : Fin x.P.g → (Fin x.P.g → ℂ) → ℂ} {z : Fin d → Fin x.P.g → ℂ}
  {ch : Fin d → x.P.L.ι}
end Zeros
def formC (g n l l' : ℕ) (t t' : ℂ) (lam lam' : ℕ → ℂ) (J : ℂ) : ℂ :=
  (t ^ (4 * degProd g n l l' ^ (3 * g + 2)) * ∏ j ∈ Finset.range (g + 1),
      lam j ^ ((-1 : ℤ) ^ j * (g.choose j : ℤ) * ((degProd g n l l' / (l - j * n)) ^ (3 * g + 2) : ℕ))) ^
      ((g * n : ℤ) - 2 * l') *
    (t' ^ (4 * degProd g n l l' ^ (3 * g + 2)) * ∏ j ∈ Finset.range (g + 1),
      lam' j ^ ((-1 : ℤ) ^ j * (g.choose j : ℤ) * ((degProd g n l l' / (l' - j * n)) ^ (3 * g + 2) : ℕ))) ^
      ((2 * l : ℤ) - g * n) *
    J ^ (8 * (degProd g n l l' ^ (3 * g + 2) : ℕ) * ((l' : ℤ) - l))
section Point
variable (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L x.P.g) {τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ} {a b : Fin x.P.g → ℂ}
  {n d : ℕ} {s : Fin x.P.g → RR x n} {F : Fin x.P.g → (Fin x.P.g → ℂ) → ℂ} {z : Fin d → Fin x.P.g → ℂ}
  {ch : Fin d → x.P.L.ι}
end Point
section An
variable {g : ℕ}
end An
end GlobalTheory.KeyKa.KaHol
end


