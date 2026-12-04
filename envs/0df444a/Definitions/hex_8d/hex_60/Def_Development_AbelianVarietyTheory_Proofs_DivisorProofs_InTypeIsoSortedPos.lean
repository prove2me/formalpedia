-- Prove2me | Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:15:17.920267+00:00
-- url     : https://prove2.me/theorems/8d603b5e-d8a9-50a3-adf0-95dadd875771
-- title:
--   In Type Iso Sorted Pos
-- statement:
--   Definitions and structural lemmas for In Type Iso Sorted Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InTypeIsoSortedPos.lean

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
namespace GlobalTheory.InertTypeIso
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : Ideal (𝓞 E))
def consEquiv (a : ℕ) (s : List ℕ) :
    inType P (a :: s) ≃ₗ[𝓞 E] (𝓞 E ⧸ P ^ a) × inType P s where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons (α := fun i : Fin (s.length + 1) => 𝓞 E ⧸ P ^ (a :: s).get i) p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨u, v⟩
    rfl
def zeroEquiv (s : List ℕ) : inType P (0 :: s) ≃ₗ[𝓞 E] inType P s :=
  haveI : Subsingleton (𝓞 E ⧸ P ^ 0) :=
    Ideal.Quotient.subsingleton_iff.mpr ((pow_zero P).trans Ideal.one_eq_top)
  (consEquiv P 0 s).trans
    { toFun := Prod.snd
      invFun := fun x => (0, x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
end GlobalTheory.InertTypeIso


