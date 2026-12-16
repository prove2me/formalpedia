-- Prove2me | Definitions.hex_eb.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorsEqEigenFrameMulInvertibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorsEqEigenFrameMulInvertibleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:30:59.103431+00:00
-- url     : https://prove2.me/theorems/eb61c749-cde9-559d-a788-4fca6d7f8742
-- title:
--   Frame Vectors Eq Eigen Frame Mul Invertible Statement
-- statement:
--   Definitions and structural lemmas for Frame Vectors Eq Eigen Frame Mul Invertible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameVectorsEqEigenFrameMulInvertibleStatement.lean

import Mathlib
import Definitions.hex_29.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorsEqEigenFrameMulInvertible
import Mathlib
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory


