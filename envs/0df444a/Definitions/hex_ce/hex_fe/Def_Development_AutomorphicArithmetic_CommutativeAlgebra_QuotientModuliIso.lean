-- Prove2me | Definitions.hex_ce.hex_fe.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientModuliIso
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientModuliIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:39:50.321491+00:00
-- url     : https://prove2.me/theorems/cefe9f58-9dd7-597a-a8ec-9ef9abbec2a1
-- title:
--   Quotient Moduli Iso
-- statement:
--   Definitions and structural lemmas for Quotient Moduli Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/QuotientModuliIso.lean

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_9e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTrivialityOfNoetherianDescent
import Definitions.hex_bb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT


