-- Prove2me | Definitions.hex_de.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTwistPlaceFinitelyManyCellsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTwistPlaceFinitelyManyCellsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T21:46:44.94786+00:00
-- url     : https://prove2.me/theorems/debc3581-0e50-587e-bc9d-bd30a69a3b96
-- title:
--   See Saw Twist Place Finitely Many Cells Statement
-- statement:
--   Definitions and structural lemmas for See Saw Twist Place Finitely Many Cells Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawTwistPlaceFinitelyManyCellsStatement.lean

import Mathlib
import Definitions.hex_37.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawTwistPlaceFinitelyManyCells
import Definitions.hex_45.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocK
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


