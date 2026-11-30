-- Prove2me | solution 1 for NUS.liveLabels_source_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:35:21.358383+00:00
-- url     : https://prove2.me/submissions/5dee98c9-3755-4da1-b672-677e0d850453

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_87.hex_11.Thm_NUS_liveLabels_mk
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {n : ℕ} {V : Type*} [DecidableEq V]
    (B : LiveBlocks n V) {i j : V} {t : Sym2 (Fin n)}
    (ht : t ∈ MinimalNUS.rectangle (B.block i) (B.block j)) :
    liveLabels B t = {i, j} := by
  obtain ⟨a, ha, b, hb, rfl⟩ := ht
  rw [liveLabels_mk, (B.mem_block_iff a i).mp ha, (B.mem_block_iff b j).mp hb]
  simp [Multiset.insert_eq_cons]
end NUS
