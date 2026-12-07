-- Prove2me | Definitions.hex_3a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicitySpaceSpannedBySatakeEigenElementsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicitySpaceSpannedBySatakeEigenElementsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:56:45.51234+00:00
-- url     : https://prove2.me/theorems/3a6a01d7-ae56-5c5d-aae3-d7abd198f4b5
-- title:
--   Multiplicity Space Spanned By Satake Eigen Elements Statement
-- statement:
--   Definitions and structural lemmas for Multiplicity Space Spanned By Satake Eigen Elements Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicitySpaceSpannedBySatakeEigenElementsStatement.lean

import Mathlib
import Definitions.hex_de.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicitySpaceSpannedBySatakeEigenElements
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar


