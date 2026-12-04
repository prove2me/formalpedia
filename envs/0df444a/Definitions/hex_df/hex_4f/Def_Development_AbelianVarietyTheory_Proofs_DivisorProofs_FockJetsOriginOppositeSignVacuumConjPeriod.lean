-- Prove2me | Definitions.hex_df.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetsOriginOppositeSignVacuumConjPeriod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetsOriginOppositeSignVacuumConjPeriod
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:15:51.593486+00:00
-- url     : https://prove2.me/theorems/df4f10d2-6bcc-579b-b781-44be9ff04024
-- title:
--   Fock Jets Origin Opposite Sign Vacuum Conj Period
-- statement:
--   Definitions and structural lemmas for Fock Jets Origin Opposite Sign Vacuum Conj Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockJetsOriginOppositeSignVacuumConjPeriod.lean

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_54.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumConjOfNegHermitianSpaceStatement
import Definitions.hex_ef.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVectorNegHermitianSpaceConjMonomialStatement
import Definitions.hex_ce.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetsUnitVacuumEqUnitMulPeriodJetsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FunObj.FockChi
end GlobalTheory.FunObj.FockChi


