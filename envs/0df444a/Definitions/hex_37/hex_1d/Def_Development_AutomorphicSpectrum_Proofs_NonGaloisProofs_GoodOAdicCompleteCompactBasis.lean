-- Prove2me | Definitions.hex_37.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
-- name    : Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:31:50.525306+00:00
-- url     : https://prove2.me/theorems/371db4e4-4eda-54be-87ae-24282ca8489f
-- title:
--   Good OAdic Complete Compact Basis
-- statement:
--   Definitions and structural lemmas for Good OAdic Complete Compact Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/GoodOAdicCompleteCompactBasis.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_2f.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateH2IffAllFiniteExtensions
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
namespace GlobalTheory.CompanionTheory.GoodCoeff
section Abstract
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
  [Algebra O LL] [IsFractionRing O LL] [TopologicalSpace LL] [T2Space LL] [IsTopologicalRing LL]
def ball (ϖ : O) (n : ℕ) : Set LL := (fun o : O => algebraMap O LL (ϖ ^ n * o)) '' Set.univ
end Abstract
section Main
variable {l : ℕ} [Fact l.Prime] {LL O : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  [CommRing O] [Algebra O LL]
end Main
end GlobalTheory.CompanionTheory.GoodCoeff


