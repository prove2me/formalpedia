-- Prove2me | Definitions.hex_9b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowRepresentationPreservesLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowRepresentationPreservesLatticeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T11:24:46.495079+00:00
-- url     : https://prove2.me/theorems/9b8a6ad5-82eb-5a1e-9f14-9a038ac90ce0
-- title:
--   Row Representation Preserves Lattice Statement
-- statement:
--   Definitions and structural lemmas for Row Representation Preserves Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowRepresentationPreservesLatticeStatement.lean

import Mathlib
import Definitions.hex_a1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowRepresentationPreservesLattice
import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop


