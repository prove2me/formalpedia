-- Prove2me | Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomSquareZeroAdditiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomSquareZeroAdditiveStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T12:42:07.84813+00:00
-- url     : https://prove2.me/theorems/926e9d15-3097-5844-bd32-a7a6fabeec3b
-- title:
--   Hom Square Zero Additive Statement
-- statement:
--   Definitions and structural lemmas for Hom Square Zero Additive Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HomSquareZeroAdditiveStatement.lean

import Mathlib
import Definitions.hex_4c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomSquareZeroAdditive
import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory


