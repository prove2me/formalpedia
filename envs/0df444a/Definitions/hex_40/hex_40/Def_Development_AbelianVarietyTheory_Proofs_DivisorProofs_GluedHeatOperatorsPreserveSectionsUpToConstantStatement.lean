-- Prove2me | Definitions.hex_40.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedHeatOperatorsPreserveSectionsUpToConstantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedHeatOperatorsPreserveSectionsUpToConstantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:29:05.004119+00:00
-- url     : https://prove2.me/theorems/40400a1a-4036-506e-91ee-de0c0870dcb1
-- title:
--   Glued Heat Operators Preserve Sections Up To Constant Statement
-- statement:
--   Definitions and structural lemmas for Glued Heat Operators Preserve Sections Up To Constant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GluedHeatOperatorsPreserveSectionsUpToConstantStatement.lean

import Mathlib
import Definitions.hex_97.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedHeatOperatorsPreserveSectionsUpToConstant
import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory


