-- Prove2me | Definitions.hex_fe.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormsFiniteGroupActionEqFlagLevelRightTransla
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFormsFiniteGroupActionEqFlagLevelRightTransla
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:01:37.297854+00:00
-- url     : https://prove2.me/theorems/fe95cd22-9bd2-5689-b68b-6cbcdd9a7078
-- title:
--   Row Forms Finite Group Action Eq Flag Level Right Transla
-- statement:
--   Definitions and structural lemmas for Row Forms Finite Group Action Eq Flag Level Right Transla, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowFormsFiniteGroupActionEqFlagLevelRightTransla.lean

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagRTup
import Definitions.hex_69.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedRowLatticesFlagLevelRightTranslationStatement
import Definitions.hex_92.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RTupQEqOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
namespace GlobalTheory.Mem.R3.RowAct
section Forms
variable {Xf : Formalism.L2.Col.Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 Xf.E))}
  (C : Formalism.L2.Col.CoefPk Xf n (Formalism.L2.Col.DecoSet Xf.E n ST SG)) (Λ : Formalism.L2.Col.LevFam Xf.E Xf.K n SG)
end Forms
end GlobalTheory.Mem.R3.RowAct
namespace GlobalTheory.Mem.R3.RowAct
end GlobalTheory.Mem.R3.RowAct


