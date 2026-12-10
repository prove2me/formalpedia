-- Prove2me | Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquareZeroInclusionHomExtStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquareZeroInclusionHomExtStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T13:05:56.939594+00:00
-- url     : https://prove2.me/theorems/ce02509b-2f7c-5c0a-b158-dacfef8529ee
-- title:
--   Square Zero Inclusion Hom Ext Statement
-- statement:
--   Definitions and structural lemmas for Square Zero Inclusion Hom Ext Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SquareZeroInclusionHomExtStatement.lean

import Mathlib
import Definitions.hex_81.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquareZeroInclusionHomExt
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


