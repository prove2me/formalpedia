-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Arith.isInert_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:27:29.642288+00:00
-- url     : https://prove2.me/submissions/b5bcf33e-134e-4966-ab9e-bc776fd6440f

import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_38.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_ArithP
import Theorems.hex_c8.hex_1d.Thm_Formalism_BasicNotions_primeClass_eq_inert_iff_symbols
import Theorems.hex_35.hex_92.Thm_Formalism_HC_HostRaw_psAt_eq_one_or
import Theorems.hex_4c.hex_07.Thm_P2M_Formalism_BasicNotions_primeClass_eq_signal_iff__5183e8dacdc7
import Theorems.hex_2b.hex_16.Thm_UpperTheory_GL_isInert_iff
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Arith
open Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.characterSumData Formalism.D5
variable (N : NumDatum)
namespace Formalism.L2.GlobalTheoryTheory.Arith
theorem _root_.solution (p : ℕ) :
    IsInert (host N) p ↔ p.Prime ∧ (N.cls p = PrimeClass.inertClass ∨ N.cls p = PrimeClass.signal) := by
  refine (UpperTheory.GL.isInert_iff N.H p).trans (and_congr_right fun hp => ?_)
  unfold NumDatum.cls
  rw [primeClass_eq_inert_iff_symbols hp, primeClass_eq_signal_iff' hp]
  constructor
  · rintro ⟨h1, h2⟩
    rcases N.H.toHostRaw.psAt_eq_one_or (hp.coprime_iff_not_dvd.2 h1) with h3 | h3
    · exact Or.inr ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
  · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
end Formalism.L2.GlobalTheoryTheory.Arith
