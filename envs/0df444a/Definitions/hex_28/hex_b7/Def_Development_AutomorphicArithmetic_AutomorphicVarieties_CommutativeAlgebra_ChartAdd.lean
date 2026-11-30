-- Prove2me | Definitions.hex_28.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartAdd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartAdd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:25:44.602787+00:00
-- url     : https://prove2.me/theorems/28b7c32a-837e-58e7-bde2-9dc4e228efc1
-- title:
--   Chart Add
-- statement:
--   Definitions and structural lemmas for Chart Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ChartAdd.lean

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_90.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartFree
import Definitions.hex_ae.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
def chart_add_equiv (F : Bool → Type) : (Σ v, F v) ≃ F true ⊕ F false where
  toFun
    | ⟨true, s⟩ => .inl s
    | ⟨false, s⟩ => .inr s
  invFun
    | .inl s => ⟨true, s⟩
    | .inr s => ⟨false, s⟩
  left_inv
    | ⟨true, _⟩ => rfl
    | ⟨false, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl
def chart_add_fam (A B : Type) : Bool → Type := fun v => Bool.rec B A v


