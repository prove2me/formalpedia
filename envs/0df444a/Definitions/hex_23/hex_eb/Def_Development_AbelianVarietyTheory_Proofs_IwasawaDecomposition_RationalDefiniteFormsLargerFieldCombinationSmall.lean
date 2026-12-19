-- Prove2me | Definitions.hex_23.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalDefiniteFormsLargerFieldCombinationSmall
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalDefiniteFormsLargerFieldCombinationSmall
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T23:42:31.437651+00:00
-- url     : https://prove2.me/theorems/23eb6102-c0b1-539b-9b1f-333ea39e1aba
-- title:
--   Rational Definite Forms Larger Field Combination Small
-- statement:
--   Definitions and structural lemmas for Rational Definite Forms Larger Field Combination Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalDefiniteFormsLargerFieldCombinationSmall.lean

import Mathlib
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqCjOneSmul
import Definitions.hex_2f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeEquivCrdOver
import Definitions.hex_cb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormsDataExtendedDataBaseChangeSameValues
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
namespace GlobalTheory.Mem.R3.Rw.JSpanPf
end GlobalTheory.Mem.R3.Rw.JSpanPf


