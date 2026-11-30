-- Prove2me | Definitions.hex_5e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlacesSelectingAdelicIdempotent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlacesSelectingAdelicIdempotent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:52:32.569062+00:00
-- url     : https://prove2.me/theorems/5e5d5327-02e9-5401-97b7-e7aafedc613c
-- title:
--   Exists Split Places Selecting Adelic Idempotent
-- statement:
--   Definitions and structural lemmas for Exists Split Places Selecting Adelic Idempotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplitPlacesSelectingAdelicIdempotent.lean

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.HalfIdem
open GlobalTheory.SplitIdem
section Local
variable (F : Type) [Field F] [NumberField F]
end Local
end GlobalTheory.HalfIdem
end


