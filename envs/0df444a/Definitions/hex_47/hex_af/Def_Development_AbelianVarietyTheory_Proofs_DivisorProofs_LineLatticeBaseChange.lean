-- Prove2me | Definitions.hex_47.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineLatticeBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineLatticeBaseChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:05.66226+00:00
-- url     : https://prove2.me/theorems/47afd93e-882c-5247-914f-22c29d1939c7
-- title:
--   Line Lattice Base Change
-- statement:
--   Definitions and structural lemmas for Line Lattice Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineLatticeBaseChange.lean

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.LineBC
variable (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
end GlobalTheory.LineBC


