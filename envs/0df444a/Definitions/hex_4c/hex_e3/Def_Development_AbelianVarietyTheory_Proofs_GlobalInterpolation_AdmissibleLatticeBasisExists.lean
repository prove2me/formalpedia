-- Prove2me | Definitions.hex_4c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExists
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:57:15.884274+00:00
-- url     : https://prove2.me/theorems/4ce37f75-39bc-5dd3-8ad5-4555b09f3775
-- title:
--   Admissible Lattice Basis Exists
-- statement:
--   Definitions and structural lemmas for Admissible Lattice Basis Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AdmissibleLatticeBasisExists.lean

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomLatticeCommensurableOrthonormal
import Definitions.hex_c9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
namespace GlobalTheory.HomLocBasis
open GlobalTheory.PlaceInt.LocBasis Module
end GlobalTheory.HomLocBasis


