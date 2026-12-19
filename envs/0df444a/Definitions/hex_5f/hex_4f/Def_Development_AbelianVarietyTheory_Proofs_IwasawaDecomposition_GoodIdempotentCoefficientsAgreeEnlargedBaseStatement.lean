-- Prove2me | Definitions.hex_5f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodIdempotentCoefficientsAgreeEnlargedBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodIdempotentCoefficientsAgreeEnlargedBaseStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T23:44:00.263313+00:00
-- url     : https://prove2.me/theorems/5f4f74e4-567e-5212-af07-abc08c771a1a
-- title:
--   Good Idempotent Coefficients Agree Enlarged Base Statement
-- statement:
--   Definitions and structural lemmas for Good Idempotent Coefficients Agree Enlarged Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GoodIdempotentCoefficientsAgreeEnlargedBaseStatement.lean

import Mathlib
import Definitions.hex_b9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodIdempotentCoefficientsAgreeEnlargedBase
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqCjOneSmul
import Definitions.hex_2f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeEquivCrdOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open GlobalTheory.Mem.KeepRef GlobalTheory.Mem.R3.Rw.WeilExt


