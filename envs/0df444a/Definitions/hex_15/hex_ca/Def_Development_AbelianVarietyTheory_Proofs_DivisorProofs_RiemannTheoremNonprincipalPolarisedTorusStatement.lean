-- Prove2me | Definitions.hex_15.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannTheoremNonprincipalPolarisedTorusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannTheoremNonprincipalPolarisedTorusStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:47:41.987196+00:00
-- url     : https://prove2.me/theorems/15ca3386-4a11-537c-8460-456c53c386a0
-- title:
--   Riemann Theorem Nonprincipal Polarised Torus Statement
-- statement:
--   Definitions and structural lemmas for Riemann Theorem Nonprincipal Polarised Torus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannTheoremNonprincipalPolarisedTorusStatement.lean

import Mathlib
import Definitions.hex_e9.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannTheoremNonprincipalPolarisedTorus
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory


