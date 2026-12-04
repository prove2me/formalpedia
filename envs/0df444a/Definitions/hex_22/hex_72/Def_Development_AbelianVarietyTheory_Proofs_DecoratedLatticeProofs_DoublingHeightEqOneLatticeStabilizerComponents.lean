-- Prove2me | Definitions.hex_22.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightEqOneLatticeStabilizerComponents
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightEqOneLatticeStabilizerComponents
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T16:15:16.007791+00:00
-- url     : https://prove2.me/theorems/22724c77-5cfd-513c-9416-42b86ba20290
-- title:
--   Doubling Height Eq One Lattice Stabilizer Components
-- statement:
--   Definitions and structural lemmas for Doubling Height Eq One Lattice Stabilizer Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingHeightEqOneLatticeStabilizerComponents.lean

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
namespace GlobalTheory.ChainOnto
end GlobalTheory.ChainOnto


