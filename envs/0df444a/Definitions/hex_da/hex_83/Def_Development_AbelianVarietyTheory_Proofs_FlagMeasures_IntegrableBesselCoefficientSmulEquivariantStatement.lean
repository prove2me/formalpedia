-- Prove2me | Definitions.hex_da.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableBesselCoefficientSmulEquivariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableBesselCoefficientSmulEquivariantStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T05:10:26.11722+00:00
-- url     : https://prove2.me/theorems/da83c71b-ab70-5b96-a139-d38b0264d16c
-- title:
--   Integrable Bessel Coefficient Smul Equivariant Statement
-- statement:
--   Definitions and structural lemmas for Integrable Bessel Coefficient Smul Equivariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrableBesselCoefficientSmulEquivariantStatement.lean

import Mathlib
import Definitions.hex_fd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrableBesselCoefficientSmulEquivariant
import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilFormulaBesselUnitaryIntegrableStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormCoeffProductFubiniIntegrableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace


