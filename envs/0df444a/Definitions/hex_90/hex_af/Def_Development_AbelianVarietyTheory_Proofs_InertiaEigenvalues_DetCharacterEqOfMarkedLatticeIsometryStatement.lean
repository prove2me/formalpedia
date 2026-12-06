-- Prove2me | Definitions.hex_90.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterEqOfMarkedLatticeIsometryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterEqOfMarkedLatticeIsometryStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:59:54.133493+00:00
-- url     : https://prove2.me/theorems/90af0208-cda6-5b80-9f16-49d43273355d
-- title:
--   Det Character Eq Of Marked Lattice Isometry Statement
-- statement:
--   Definitions and structural lemmas for Det Character Eq Of Marked Lattice Isometry Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DetCharacterEqOfMarkedLatticeIsometryStatement.lean

import Mathlib
import Definitions.hex_98.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterEqOfMarkedLatticeIsometry
import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_19.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecEqZeroOfComplex
import Definitions.hex_79.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MarkedIsometryHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix


