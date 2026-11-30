-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_UnitFactorizationTheorem___trans_507f1c67b5b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:20:29.525395+00:00
-- url     : https://prove2.me/submissions/d16ee119-90e3-4855-a742-912d35fafa33

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
import Theorems.hex_7b.hex_06.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_Tv_S
import Theorems.hex_b4.hex_c4.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_X_add
import Theorems.hex_d8.hex_81.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_X_one
import Theorems.hex_6d.hex_c8.Thm_LateralTheory_DivDb_UnitFactorizationTheorem_X_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}
namespace LateralTheory.DivDb.UnitFactorizationTheorem
theorem _root_.solution (hp : Sys p) (hE : MUnits A p E) (t : TransvectionStruct {j // j ∈ Bk E r} C) :
    Ψ p E r t.toMatrix ∈ S A p := by
  apply Tv_S hp
  have h : Ψ p E r t.toMatrix = 1 + p t.i * (t.c • E t.i t.j) * p t.j := by
    rw [Ψ, TransvectionStruct.toMatrix, transvection, X_add, X_one hE, X_single, mul_smul_comm,
      smul_mul_assoc, hE.2.2.1]
    abel
  rw [h]
  exact Submonoid.subset_closure
    ⟨_, A.smul_mem (hE.1 _ _) _, t.i, t.j, fun h => t.hij (Subtype.ext h), rfl⟩
end LateralTheory.DivDb.UnitFactorizationTheorem
