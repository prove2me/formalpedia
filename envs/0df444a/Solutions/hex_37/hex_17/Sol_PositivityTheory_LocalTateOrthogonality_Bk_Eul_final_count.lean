-- Prove2me | solution 1 for PositivityTheory.LocalTateOrthogonality.Bk.Eul.final_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:06:50.626859+00:00
-- url     : https://prove2.me/submissions/ed5afb94-4856-4df8-9209-cc2d15b29efe

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_41.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesMulInvariantsDiscrete
import Definitions.hex_06.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsPerfectCharacterQuotientStatement
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_ad.hex_20.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_CardH0TwistedDual
import Definitions.hex_07.hex_ca.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_BkPair
import Definitions.hex_01.hex_ba.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_EquivariantB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk PositivityTheory.LocalTateOrthogonality.Bk.Eul
namespace PositivityTheory.LocalTateOrthogonality.Bk.Eul
theorem _root_.solution (h1 w z h0 h0' q a d : ℕ) (hw : 0 < w) (hq : w = q ^ a)
    (hC : h1 * w = z * h0) (hZ : z = h0' * w ^ (d + 1)) : h1 = h0 * h0' * q ^ (a * d) := by
  apply Nat.eq_of_mul_eq_mul_right hw
  rw [hC, hZ, pow_succ, pow_mul, ← hq]
  ring
end PositivityTheory.LocalTateOrthogonality.Bk.Eul
