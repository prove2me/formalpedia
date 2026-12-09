-- Prove2me | Definitions.hex_05.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdelicUnitaryConjIntegralFrame
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdelicUnitaryConjIntegralFrame
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T17:43:30.209238+00:00
-- url     : https://prove2.me/theorems/05a942e9-d173-5168-953a-292614d485f4
-- title:
--   Finite Adelic Unitary Conj Integral Frame
-- statement:
--   Definitions and structural lemmas for Finite Adelic Unitary Conj Integral Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteAdelicUnitaryConjIntegralFrame.lean

import Mathlib
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_9a.hex_6f.Def_Formalism_LocalToGlobal_Columns_MtHeckeSum
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CorrectionOfTransport
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeCongruenceInLevelCharacterOne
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
open GlobalTheory.Mem.R3.LiftBrg
noncomputable section
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.R3.LiftBrg.FrameEquiv
end GlobalTheory.Mem.R3.LiftBrg.FrameEquiv


