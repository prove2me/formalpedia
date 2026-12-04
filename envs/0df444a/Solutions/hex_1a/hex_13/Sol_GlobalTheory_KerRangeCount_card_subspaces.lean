-- Prove2me | solution 1 for GlobalTheory.KerRangeCount.card_subspaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:34.602681+00:00
-- url     : https://prove2.me/submissions/5e43533e-16cb-4f1c-a42e-581335d70487

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_49.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CardSubspacesOfFinrankMulCardBases
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Theorems.hex_03.hex_e0.Thm_GlobalTheory_KerRangeCount_gaussBin_mul_prod
import Theorems.hex_b5.hex_c1.Thm_GlobalTheory_KerRangeCount_cast_prod_sub
import Theorems.hex_91.hex_93.Thm_Formalism_L2_Col_gaussBin_eq_zero
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_cc.hex_74.Thm_GlobalTheory_SubspaceNumber_card_subspaces_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.KerRangeCount
variable {k V : Type} [Field k] [Fintype k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
namespace GlobalTheory.KerRangeCount
theorem _root_.solution (i : ℕ) : Nat.card {W : Submodule k V // Module.finrank k W = i} =
    gaussBin (Fintype.card k) (Module.finrank k V) i := by
  by_cases hi : i ≤ Module.finrank k V
  · have h := GlobalTheory.SubspaceNumber.card_subspaces_mul k V i hi
    rw [Nat.card_eq_fintype_card (α := k)] at h
    have h1 := congrArg (Nat.cast : ℕ → ℤ) h
    rw [Nat.cast_mul, cast_prod_sub Fintype.card_ne_zero le_rfl, cast_prod_sub Fintype.card_ne_zero hi,
      ← gaussBin_mul_prod (Fintype.card k) (Module.finrank k V) i] at h1
    refine Nat.cast_injective (R := ℤ) (mul_right_cancel₀ ?_ h1)
    refine Finset.prod_ne_zero_iff.2 fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h2 : (1 : ℤ) < Fintype.card k := by exact_mod_cast Fintype.one_lt_card
    exact (sub_pos.2 (pow_lt_pow_right₀ h2 hj)).ne'
  · have : IsEmpty {W : Submodule k V // Module.finrank k W = i} :=
      ⟨fun W => by have := W.1.finrank_le; have := W.2; omega⟩
    rw [Nat.card_of_isEmpty, gaussBin_eq_zero _ (by omega)]
end GlobalTheory.KerRangeCount
