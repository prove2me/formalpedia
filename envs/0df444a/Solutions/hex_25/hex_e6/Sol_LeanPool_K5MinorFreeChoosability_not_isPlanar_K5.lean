-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.not_isPlanar_K5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:32:11.639724+00:00
-- url     : https://prove2.me/submissions/c3452307-c4d1-4256-b65b-d76babd1335c

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Theorems.hex_04.hex_12.Thm_LeanPool_K5MinorFreeChoosability_card_neighbor_le_card_sameCycle
public import Theorems.hex_41.hex_86.Thm_LeanPool_K5MinorFreeChoosability_three_le_card_face
public import Theorems.hex_32.hex_70.Thm_LeanPool_K5MinorFreeChoosability_one_le_numComponents
public import Theorems.hex_9f.hex_75.Thm_LeanPool_K5MinorFreeChoosability_MinorModel_SameBranch_trans
public import Theorems.hex_dd.hex_57.Thm_LeanPool_K5MinorFreeChoosability_RIn_trans
public import Theorems.hex_60.hex_68.Thm_LeanPool_K5MinorFreeChoosability_card_dart_eq_two_mul
public import Theorems.hex_f0.hex_fd.Thm_LeanPool_K5MinorFreeChoosability_mul_numClasses_le


set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := by
  rintro ⟨P⟩
  have h0 := P.eulerDefect_eq_zero
  have hn : Nat.card (⊤ : SimpleGraph (Fin 5)).Dart = 20 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hdeg : ∀ v : Fin 5, 4 ≤ Nat.card {u // (⊤ : SimpleGraph (Fin 5)).Adj v u} := by
    intro v
    rw [Nat.card_eq_fintype_card]
    revert v
    decide
  have hα := card_dart_eq_two_mul (⊤ : SimpleGraph (Fin 5))
  have hσ : 4 * cycleCount P.rot ≤ Nat.card (⊤ : SimpleGraph (Fin 5)).Dart :=
    mul_numClasses_le _ 4 fun d =>
      (hdeg d.fst).trans (card_neighbor_le_card_sameCycle P.isRotationSystem d)
  have hφ : 3 * cycleCount (P.rot * dartSymm _) ≤ Nat.card (⊤ : SimpleGraph (Fin 5)).Dart :=
    mul_numClasses_le _ 3 fun d =>
      three_le_card_face P.isRotationSystem (fun v => le_trans (by norm_num) (hdeg v)) d
  have hne : Nonempty (⊤ : SimpleGraph (Fin 5)).Dart :=
    ⟨⟨((0 : Fin 5), (1 : Fin 5)), by decide⟩⟩
  have hK := one_le_numComponents P.rot (dartSymm (⊤ : SimpleGraph (Fin 5)))
  unfold eulerDefect at h0
  omega
end LeanPool.K5MinorFreeChoosability
