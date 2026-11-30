-- Prove2me | Definitions.hex_a3.hex_60.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MjBase
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_MjBase
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:08:45.192299+00:00
-- url     : https://prove2.me/theorems/a360c8e2-5778-5782-b021-2f2bcc7597de
-- title:
--   Mj Base
-- statement:
--   Definitions and structural lemmas for Mj Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/MjBase.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_00.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfInd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
namespace PositivityTheory.HtPt.Mj
variable {R : Type} [CommRing R]
variable {X Y Z : Type}
def pspan (A : Subalgebra R (X → R)) (B : Subalgebra R (Y → R)) : Submodule R (X × Y → R) :=
  Submodule.span R {g | ∃ a ∈ A, ∃ b ∈ B, g = fun z => a z.1 * b z.2}
variable {T H : Type} [CommGroup T] [CommGroup H]
theorem res_mem (ι : H →* T) {A : Subalgebra R (T → R)} {f : T → R} (hf : f ∈ A) :
    (fun h => f (ι h)) ∈ resOrder ι A := ⟨f, hf, rfl⟩
def resMap (ι : H →* T) (A : Subalgebra R (T → R)) : A →ₗ[R] resOrder ι A where
  toFun f := ⟨fun h => f.1 (ι h), res_mem ι f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end PositivityTheory.HtPt.Mj


