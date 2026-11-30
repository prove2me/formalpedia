-- Prove2me | Definitions.hex_95.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIntegralIdelesEulerProduct
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIntegralIdelesEulerProduct
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:50:01.249379+00:00
-- url     : https://prove2.me/theorems/95c71830-e9c4-4d7c-a8b6-f8188e419314
-- title:
--   Has Sum Integral Ideles Euler Product
-- statement:
--   Definitions and structural lemmas for Has Sum Integral Ideles Euler Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumIntegralIdelesEulerProduct.lean

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_0a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallLocInShift
import Definitions.hex_61.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsInCMFieldTwoPrimesDegreeOneStatement
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplitStatement
import Definitions.hex_36.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCosetsUnitIdelesCompletedOrderStatement
import Definitions.hex_5f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSectionIntegralFiniteIdeleUpToUnitsStatement
import Definitions.hex_a7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitRepresentativesSplitPrimeStatement
import Definitions.hex_6c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserSplitPlaceCmOrderNonunitStatement
import Definitions.hex_6c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceUniformiserIdeleStatement
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPairStatement
import Definitions.hex_64.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConductorTimesSplitPrimesExponentsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal Filter Topology
namespace GlobalTheory.CMVal.Euler
variable {E : Type} [Field E] [NumberField E]
def FS (c : Ideal (OF E)) (χ : HChar E) (S : ℂ) (m : HeightOneSpectrum (OF E) → ℕ) (T : Finset (HeightOneSpectrum (𝓞 E))) : ℂ :=
  ∑' z, cs (hatOUnits c) (omega χ S) (MS m T) z
abbrev fib (v : HeightOneSpectrum (OF E)) : Finset (HeightOneSpectrum (𝓞 E)) :=
  Formalism.L2.Host.aboveF (L := E) (maximalRealSubfield E) v
section
variable {c : Ideal (OF E)} {χ : HChar E} {S : ℂ} (hω : ∀ u ∈ hatOUnits c, omega χ S u = 1)
  (hB : Summable (cs (hatOUnits c) (omega χ S) intI)) (hu : IsUnitary χ) (hS : 0 < S.re)
  {m : HeightOneSpectrum (OF E) → ℕ} (hm : ∀ v, m v ≤ expIn c v)
variable [IsCMField E]
end
section
variable {c : Ideal (OF E)} {χ : HChar E} {S : ℂ} (hω : ∀ u ∈ hatOUnits c, omega χ S u = 1)
  (hB : Summable (cs (hatOUnits c) (omega χ S) intI)) (hu : IsUnitary χ) (hS : 0 < S.re)
  {m : HeightOneSpectrum (OF E) → ℕ} (hm : ∀ v, m v ≤ expIn c v) [IsCMField E]
def eFactor (χ : HChar E) (S : ℂ) (q : HeightOneSpectrum (OF E)) (P : HeightOneSpectrum (𝓞 E)) : ℂ :=
  (1 - (val χ P : ℂ) * (Ideal.absNorm q.asIdeal : ℂ) ^ (-S)) * (1 - (val χ P : ℂ)⁻¹ * (Ideal.absNorm q.asIdeal : ℂ) ^ (-S)) +
    ((Ideal.absNorm q.asIdeal : ℂ) - 1) * ((Ideal.absNorm q.asIdeal : ℂ) ^ (-S)) ^ 2
end
end GlobalTheory.CMVal.Euler


