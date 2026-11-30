-- Prove2me | Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:01:28.434447+00:00
-- url     : https://prove2.me/theorems/d05f1149-481a-4928-ac03-b8c7fe0bd6e3
-- title:
--   First Claim Lemma Two Four Of Lemma Two Three
-- statement:
--   Definitions and structural lemmas for First Claim Lemma Two Four Of Lemma Two Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FirstClaimLemmaTwoFourOfLemmaTwoThree.lean

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Theorems.hex_2c.hex_ca.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_floor_div_le
import Theorems.hex_5d.hex_96.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_lip_triv
import Theorems.hex_5d.hex_49.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_sum_vM_le
import Theorems.hex_dc.hex_7f.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_truncC
import Theorems.hex_14.hex_39.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_truncR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes.Br
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Formalism.HermitianLattices.GL2PrimeSums (psum psumR Gchi Gone)
open Formalism.LFunctionChainParameters.ThickSetMeanBounds.AN (truncC truncR sum_vM_le floor_div_le lip_triv)
def Fc (c : ℕ → ℂ) (ell : ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, c n * ((y / n - 1 : ℝ) : ℂ) + (y : ℂ) * ell
def dom (t : ℝ) : ℝ := 1 / (t * Real.log t ^ 2)
def rem (a : ℕ → ℂ) (m : ℂ) (t : ℝ) : ℂ := (∑ k ∈ Icc 1 ⌊t⌋₊, a k) - m * t
def RemBound (a : ℕ → ℂ) (m : ℂ) : Prop :=
  ∃ K x₁ : ℝ, 1 < x₁ ∧ ∀ t : ℝ, x₁ ≤ t → ‖rem a m t‖ ≤ K * t / Real.log t ^ 2
def aChi {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ := (abelian₂ n : ℂ) * χ (n : ZMod N)
end Formalism.MainNotions.ShortIntervalPrimes.Br
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Formalism.HermitianLattices.GL2PrimeSums (psum psumR Gchi Gone)
open Br
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology
def projection_sandwich_lattice (C : ℝ) : Prop :=
  ∀ Q : ℝ, 1 ≤ Q →
    (∑ N ∈ Finset.range ⌊Q⌋₊, ({χ : DirichletCharacter ℂ (N + 1) |
      χ.IsPrimitive ∧ IsRealChar χ ∧ ¬ GoodFor Q χ}.ncard : ℝ)) ≤ C * Q ^ ((1 : ℝ) / 4)
def MassRatio₂ (x eps C : ℝ) : Prop :=
  ∀ Q : ℝ, 0 < Q → x ^ (eps / 6) ≤ Real.log Q → Real.log Q ≤ x ^ (eps / 4) →
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → GoodFor Q χ →
      (∃ S : ℂ, TailSum χ (zz x) S ∧ ‖(x : ℂ) * S‖ ≤ x ^ eps) ∧
      ‖logDerivativeAtOne χ‖ ≤ C * Real.log x
open Classical in

def badZero (Q : ℝ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  if h : ∃ s : ℂ, 1 - 1 / 400 < s.re ∧ |s.im| ≤ Q ∧ DirichletCharacter.LFunction χ s = 0
  then h.choose else 0
def PsiBounds (C1 c1 : ℝ) : Prop :=
  ∀ Q : ℝ, 0 < Q → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → GoodFor Q χ →
    (∀ u : ℝ, 2 ≤ u → ‖psi0 χ u‖ ≤
      C1 * (u ^ (1 - (1 : ℝ) / 400) * Real.log (u * Q) ^ 2 + u / Q * Real.log (u * Q) ^ 2)) ∧
    (∀ u : ℝ, Real.exp (Real.log Q ^ 2) ≤ u →
      ‖psi0 χ u‖ ≤ C1 * u * Real.exp (-c1 * Real.sqrt (Real.log u)))
def ZeroSum (C2 : ℝ) : Prop :=
  ∀ Q : ℝ, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → GoodFor Q χ →
    ∀ T : ℝ, 1 ≤ T → ∑ᶠ ρ ∈ ZerosBelow χ T, (zOrd χ ρ : ℝ) / ‖ρ‖ ≤ C2 * Real.log (Q * T) ^ 2
def FirstPsiBound (C1 : ℝ) : Prop :=
  ∀ Q : ℝ, 0 < Q → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → GoodFor Q χ →
    ∀ u : ℝ, 2 ≤ u → ‖psi0 χ u‖ ≤
      C1 * (u ^ (1 - (1 : ℝ) / 400) * Real.log (u * Q) ^ 2 + u / Q * Real.log (u * Q) ^ 2)
def SecondPsiBound (C1 c1 : ℝ) : Prop :=
  ∀ Q : ℝ, 0 < Q → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → GoodFor Q χ →
    ∀ u : ℝ, Real.exp (Real.log Q ^ 2) ≤ u →
      ‖psi0 χ u‖ ≤ C1 * u * Real.exp (-c1 * Real.sqrt (Real.log u))
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
section ShortIntervalLowerBound
variable (K0 : Type) [Field K0] [NumberField K0]
def GrBound : Prop :=
  ∀ qq : Ideal (NumberField.RingOfIntegers K0), qq ≠ ⊥ → 1 ≤ grCard K0 qq ∧ (grCard K0 qq : ℝ) ≤ Bmod K0 qq
def Deg2Bound : Prop :=
  ∀ (qq I0 : Ideal (NumberField.RingOfIntegers K0)) (Y : ℝ), 1 ≤ Y →
    (Set.ncard {P : Ideal (NumberField.RingOfIntegers K0) | P.IsPrime ∧ CoprimeTo K0 qq P ∧ RayRel K0 qq P I0 ∧
      ¬ (Ideal.absNorm P).Prime ∧ (Ideal.absNorm P : ℝ) ≤ Y} : ℝ) ≤ 2 * Real.sqrt Y
variable {K0}
end ShortIntervalLowerBound
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
def Conclusion4a (x eps : ℝ) : Prop :=
  ∀ m0 : ℕ, 0 < m0 → 8 ∣ m0 →
    (∀ p : ℕ, p.Prime → p ∣ m0 → (p : ℝ) ≤ x ^ (eps / 5) ∨ zz x < p) →
  ∀ a0 : ℤ, IsCoprime a0 (m0 : ℤ) → a0 % 4 = 3 →
  ∀ X : ℝ, 0 < X → (1 / 4) * Real.log x ^ 2 * Real.log m0 ≤ Real.log X →
    x ^ (eps / 6) ≤ Real.log X →
    X ^ ((9 : ℝ) / 10) ≤ ((PPset m0 a0 X).card : ℝ)
def Conclusion4b (x eps C : ℝ) : Prop :=
  ∀ m0 : ℕ, 0 < m0 → 8 ∣ m0 →
    (∀ p : ℕ, p.Prime → p ∣ m0 → (p : ℝ) ≤ x ^ (eps / 5) ∨ zz x < p) →
  ∀ a0 : ℤ, IsCoprime a0 (m0 : ℤ) → a0 % 4 = 3 →
  ∀ X : ℝ, 0 < X → (1 / 4) * Real.log x ^ 2 * Real.log m0 ≤ Real.log X →
    x ^ (eps / 6) ≤ Real.log X →
  ∀ ka : ℕ → ℂ, (∀ n, ‖ka n‖ ≤ 1) → ka 1 = 1 → (∀ a b, ka (a * b) = ka a * ka b) →
    (∑ q ∈ PPset m0 a0 X,
        ‖∑ n ∈ Finset.Icc 1 ⌊zz x⌋₊, (cn x n : ℂ) * ka n * kron (-(q : ℤ)) n‖ ^ 2) /
      ((PPset m0 a0 X).card : ℝ) ≤ C * x * Real.log x
def idQ (n : ℕ) : Ideal (NumberField.RingOfIntegers ℚ) := Ideal.span {(n : NumberField.RingOfIntegers ℚ)}
def RatDict : Prop :=
  ∀ m a : ℕ, 3 ≤ m → Nat.Coprime a m → CoprimeTo ℚ (idQ m) (idQ a) ∧ ∀ Y h : ℝ,
    nDeg1 ℚ (idQ m) (idQ a) Y h ≤
      ((Ioc ⌊Y⌋₊ ⌊Y * (1 + h)⌋₊).filter (fun p => p.Prime ∧ p ≡ a [MOD m])).card
local notation "OQ" => NumberField.RingOfIntegers ℚ
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open NumberField
section Deg2
variable {K0 : Type} [Field K0] [NumberField K0]
end Deg2
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
def lamE (D : Formalism.BasicNotions.D7) : ℝ := max 1 (Real.log (NE D))
def PsiThin (D : Formalism.BasicNotions.D7) (x eps C c : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsCharED D χ →
    ∀ u : ℝ, Real.exp (x ^ (eps / 3)) / 3 ≤ u → ‖psi0 χ u‖ ≤
      C * u * (Real.log u + lamE D) ^ 2 * Real.exp (-c * Real.log u / (lamE D + Real.sqrt (Real.log u)))
def ThinE (D : Formalism.BasicNotions.D7) (x eps c : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsCharED D χ →
    ∀ y : ℝ, Real.exp (x ^ (eps / 3)) / 3 ≤ y → ‖gChi χ y‖ ≤ y * Real.exp (-(c * x ^ (eps / 8)))
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology
def ZeroFreeE (D : D7) (c : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsCharED D χ → ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
    DirichletCharacter.LFunction χ ρ = 0 → ρ.re ≤ 1 - c / (lamE D + Real.log (|ρ.im| + 3))
def CondE (D : D7) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsCharED D χ → (N : ℝ) ≤ NE D
def ZeroSumE (D : D7) (C2 : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsCharED D χ → ∀ T : ℝ, 1 ≤ T →
    ∑ᶠ ρ ∈ ZerosBelow χ T, (zOrd χ ρ : ℝ) / ‖ρ‖ ≤ C2 * (lamE D + Real.log T) ^ 2
def InvE (D : D7) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsCharED D χ → IsCharED D χ⁻¹
def RealNoExcE (D : D7) (c : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsCharED D χ → IsRealChar χ → 3 ≤ N → ∀ b : ℝ, 1 - 1 / 400 < b →
    b < 1 → 1 - c / Real.log ((NE D : ℝ) * 3) ≤ b → DirichletCharacter.LFunction χ b ≠ 0
def RealClassE (D : D7) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsCharED D χ → IsRealChar χ →
    N ∣ 8 * oddQS D ∨ D.host.q ∣ N ∨ D.host.d ∣ N
def RealBoxE (D : D7) : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), IsCharED D χ → IsRealChar χ → (D.host.q ∣ N ∨ D.host.d ∣ N) →
    ∀ b : ℝ, 1 - 1 / 400 < b → DirichletCharacter.LFunction χ b ≠ 0
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology DirichletCharacter
def Jc (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
def MuBound (x eps C' c' : ℝ) : Prop :=
  ∀ m0 : ℕ, 0 < m0 → 8 ∣ m0 →
    (∀ p : ℕ, p.Prime → p ∣ m0 → (p : ℝ) ≤ x ^ (eps / 5) ∨ zz x < p) →
  ∀ a0 : ℤ, IsCoprime a0 (m0 : ℤ) → a0 % 4 = 3 →
  ∀ X : ℝ, 0 < X → (1 / 4) * Real.log x ^ 2 * Real.log m0 ≤ Real.log X →
    x ^ (eps / 6) ≤ Real.log X →
  ∃ nStar : ℕ, ∀ n n' : ℕ, n ∈ Finset.Icc 1 ⌊zz x⌋₊ → n' ∈ Finset.Icc 1 ⌊zz x⌋₊ →
    IsPrimePow n → IsPrimePow n' → Formalism.HermitianLattices.GL2PrimeSums.outPart m0 (n * n') ≠ 1 →
    Formalism.HermitianLattices.GL2PrimeSums.outPart m0 (n * n') ≠ nStar →
    |(∑ q ∈ PPset m0 a0 X, (jacobiSym ((n * n' : ℕ) : ℤ) q : ℝ)) / ((PPset m0 a0 X).card : ℝ)| ≤
      C' * Real.exp (-c' * Real.log x ^ 2)
end Formalism.MainNotions.ShortIntervalPrimes
end
noncomputable section
namespace Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
end Formalism.MainNotions.ShortIntervalPrimes
end


