-- Prove2me | Definitions.hex_6c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenlatticeSlopeLowerBoundDefiniteCase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenlatticeSlopeLowerBoundDefiniteCase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:42:44.854584+00:00
-- url     : https://prove2.me/theorems/6c0f927a-744b-565d-9986-ae05857d25b8
-- title:
--   Eigenlattice Slope Lower Bound Definite Case
-- statement:
--   Definitions and structural lemmas for Eigenlattice Slope Lower Bound Definite Case, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenlatticeSlopeLowerBoundDefiniteCase.lean

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCaseCuspFormFibreSlopeGeBoundStatement
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMoveEigenlatticeSlopeDefiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
namespace GlobalTheory.DefPt
end GlobalTheory.DefPt


