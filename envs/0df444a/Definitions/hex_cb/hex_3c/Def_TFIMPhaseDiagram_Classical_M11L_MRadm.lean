-- Prove2me | Definitions.hex_cb.hex_3c.Def_TFIMPhaseDiagram_Classical_M11L_MRadm
-- name    : TFIMPhaseDiagram_Classical_M11L_MRadm
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:08:53.56367+00:00
-- url     : https://prove2.me/theorems/cb3cb84c-575e-5af7-a6c8-b68272e3a2d7
-- title:
--   Theorem 11 program verification, module MRadm
-- statement:
--   Library module `MRadm` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_0b.hex_1e.Def_TFIMPhaseDiagram_Classical_M11L_G_MB0x

set_option autoImplicit false
set_option linter.all false
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical

section Adm
lemma rat0 : ∃ q : ℚ, (0:ℝ) = (q:ℝ) := ⟨0, by simp⟩
lemma rat1 : ∃ q : ℚ, (1:ℝ) = (q:ℝ) := ⟨1, by simp⟩
lemma rat2 : ∃ q : ℚ, (2:ℝ) = (q:ℝ) := ⟨2, by norm_num⟩
lemma ratN (k : ℕ) [k.AtLeastTwo] : ∃ q : ℚ, (OfNat.ofNat k : ℝ) = (q:ℝ) := ⟨OfNat.ofNat k, by simp⟩
lemma adm_app {A B : RAMProgram} (hA : ∀ i ∈ A, AllowedInstruction i) (hB : ∀ i ∈ B, AllowedInstruction i) :
    ∀ i ∈ A ++ B, AllowedInstruction i := by
  intro i hi; rcases List.mem_append.1 hi with h | h
  · exact hA i h
  · exact hB i h
lemma adm_start0 : ∀ i ∈ b_start0, AllowedInstruction i := by
  simp only [b_start0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_start1 : ∀ i ∈ b_start1, AllowedInstruction i := by
  simp only [b_start1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_after0 : ∀ i ∈ b_after0, AllowedInstruction i := by
  simp only [b_after0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CVh0 : ∀ i ∈ b_CVh0, AllowedInstruction i := by
  simp only [b_CVh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CVh1 : ∀ i ∈ b_CVh1, AllowedInstruction i := by
  simp only [b_CVh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CVb0 : ∀ i ∈ b_CVb0, AllowedInstruction i := by
  simp only [b_CVb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CVb1 : ∀ i ∈ b_CVb1, AllowedInstruction i := by
  simp only [b_CVb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CVa0 : ∀ i ∈ b_CVa0, AllowedInstruction i := by
  simp only [b_CVa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CVa1 : ∀ i ∈ b_CVa1, AllowedInstruction i := by
  simp only [b_CVa1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_pro0 : ∀ i ∈ b_pro0, AllowedInstruction i := by
  simp only [b_pro0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SQh0 : ∀ i ∈ b_SQh0, AllowedInstruction i := by
  simp only [b_SQh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SQh1 : ∀ i ∈ b_SQh1, AllowedInstruction i := by
  simp only [b_SQh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SQb0 : ∀ i ∈ b_SQb0, AllowedInstruction i := by
  simp only [b_SQb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SQb1 : ∀ i ∈ b_SQb1, AllowedInstruction i := by
  simp only [b_SQb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SQa0 : ∀ i ∈ b_SQa0, AllowedInstruction i := by
  simp only [b_SQa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CPh0 : ∀ i ∈ b_CPh0, AllowedInstruction i := by
  simp only [b_CPh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CPh1 : ∀ i ∈ b_CPh1, AllowedInstruction i := by
  simp only [b_CPh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CPb0 : ∀ i ∈ b_CPb0, AllowedInstruction i := by
  simp only [b_CPb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CPb1 : ∀ i ∈ b_CPb1, AllowedInstruction i := by
  simp only [b_CPb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CPa0c0 : ∀ i ∈ b_CPa0c0, AllowedInstruction i := by
  simp only [b_CPa0c0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_CPa0c1 : ∀ i ∈ b_CPa0c1, AllowedInstruction i := by
  simp only [b_CPa0c1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_STh0 : ∀ i ∈ b_STh0, AllowedInstruction i := by
  simp only [b_STh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_STh1 : ∀ i ∈ b_STh1, AllowedInstruction i := by
  simp only [b_STh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_STb0c0 : ∀ i ∈ b_STb0c0, AllowedInstruction i := by
  simp only [b_STb0c0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_STb0c1 : ∀ i ∈ b_STb0c1, AllowedInstruction i := by
  simp only [b_STb0c1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RSh0 : ∀ i ∈ b_RSh0, AllowedInstruction i := by
  simp only [b_RSh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RSh1 : ∀ i ∈ b_RSh1, AllowedInstruction i := by
  simp only [b_RSh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RSb0 : ∀ i ∈ b_RSb0, AllowedInstruction i := by
  simp only [b_RSb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RSb1 : ∀ i ∈ b_RSb1, AllowedInstruction i := by
  simp only [b_RSb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RSa0c0 : ∀ i ∈ b_RSa0c0, AllowedInstruction i := by
  simp only [b_RSa0c0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RSa0c1 : ∀ i ∈ b_RSa0c1, AllowedInstruction i := by
  simp only [b_RSa0c1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RSa0c2 : ∀ i ∈ b_RSa0c2, AllowedInstruction i := by
  simp only [b_RSa0c2, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RSa0c3 : ∀ i ∈ b_RSa0c3, AllowedInstruction i := by
  simp only [b_RSa0c3, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RSa1 : ∀ i ∈ b_RSa1, AllowedInstruction i := by
  simp only [b_RSa1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_STa0c0 : ∀ i ∈ b_STa0c0, AllowedInstruction i := by
  simp only [b_STa0c0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_STa0c1 : ∀ i ∈ b_STa0c1, AllowedInstruction i := by
  simp only [b_STa0c1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_parB0c0 : ∀ i ∈ b_parB0c0, AllowedInstruction i := by
  simp only [b_parB0c0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_parB0c1 : ∀ i ∈ b_parB0c1, AllowedInstruction i := by
  simp only [b_parB0c1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_parC0 : ∀ i ∈ b_parC0, AllowedInstruction i := by
  simp only [b_parC0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_parD0 : ∀ i ∈ b_parD0, AllowedInstruction i := by
  simp only [b_parD0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_parE0 : ∀ i ∈ b_parE0, AllowedInstruction i := by
  simp only [b_parE0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_NMh0 : ∀ i ∈ b_NMh0, AllowedInstruction i := by
  simp only [b_NMh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_NMh1 : ∀ i ∈ b_NMh1, AllowedInstruction i := by
  simp only [b_NMh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_NMb0 : ∀ i ∈ b_NMb0, AllowedInstruction i := by
  simp only [b_NMb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_NMb1 : ∀ i ∈ b_NMb1, AllowedInstruction i := by
  simp only [b_NMb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_NMa0 : ∀ i ∈ b_NMa0, AllowedInstruction i := by
  simp only [b_NMa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RXh0 : ∀ i ∈ b_RXh0, AllowedInstruction i := by
  simp only [b_RXh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RXh1 : ∀ i ∈ b_RXh1, AllowedInstruction i := by
  simp only [b_RXh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RXb0 : ∀ i ∈ b_RXb0, AllowedInstruction i := by
  simp only [b_RXb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RXb1 : ∀ i ∈ b_RXb1, AllowedInstruction i := by
  simp only [b_RXb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RXa0 : ∀ i ∈ b_RXa0, AllowedInstruction i := by
  simp only [b_RXa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_HMIh0 : ∀ i ∈ b_HMIh0, AllowedInstruction i := by
  simp only [b_HMIh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_HMIh1 : ∀ i ∈ b_HMIh1, AllowedInstruction i := by
  simp only [b_HMIh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_HMIb0 : ∀ i ∈ b_HMIb0, AllowedInstruction i := by
  simp only [b_HMIb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_HMIb1 : ∀ i ∈ b_HMIb1, AllowedInstruction i := by
  simp only [b_HMIb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_HMIa0 : ∀ i ∈ b_HMIa0, AllowedInstruction i := by
  simp only [b_HMIa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_DLh0 : ∀ i ∈ b_DLh0, AllowedInstruction i := by
  simp only [b_DLh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_DLh1 : ∀ i ∈ b_DLh1, AllowedInstruction i := by
  simp only [b_DLh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_DLb0c0 : ∀ i ∈ b_DLb0c0, AllowedInstruction i := by
  simp only [b_DLb0c0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_DLb0c1 : ∀ i ∈ b_DLb0c1, AllowedInstruction i := by
  simp only [b_DLb0c1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_PWh0 : ∀ i ∈ b_PWh0, AllowedInstruction i := by
  simp only [b_PWh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_PWh1 : ∀ i ∈ b_PWh1, AllowedInstruction i := by
  simp only [b_PWh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_PWb0 : ∀ i ∈ b_PWb0, AllowedInstruction i := by
  simp only [b_PWb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_PWb1 : ∀ i ∈ b_PWb1, AllowedInstruction i := by
  simp only [b_PWb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_PWa0 : ∀ i ∈ b_PWa0, AllowedInstruction i := by
  simp only [b_PWa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_PWa1 : ∀ i ∈ b_PWa1, AllowedInstruction i := by
  simp only [b_PWa1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_DLa0 : ∀ i ∈ b_DLa0, AllowedInstruction i := by
  simp only [b_DLa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_ELh0 : ∀ i ∈ b_ELh0, AllowedInstruction i := by
  simp only [b_ELh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_ELh1 : ∀ i ∈ b_ELh1, AllowedInstruction i := by
  simp only [b_ELh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_ELb0 : ∀ i ∈ b_ELb0, AllowedInstruction i := by
  simp only [b_ELb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RHh0 : ∀ i ∈ b_RHh0, AllowedInstruction i := by
  simp only [b_RHh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RHh1 : ∀ i ∈ b_RHh1, AllowedInstruction i := by
  simp only [b_RHh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RHb0 : ∀ i ∈ b_RHb0, AllowedInstruction i := by
  simp only [b_RHb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SGh0 : ∀ i ∈ b_SGh0, AllowedInstruction i := by
  simp only [b_SGh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SGh1 : ∀ i ∈ b_SGh1, AllowedInstruction i := by
  simp only [b_SGh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SGb0 : ∀ i ∈ b_SGb0, AllowedInstruction i := by
  simp only [b_SGb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_JSh0 : ∀ i ∈ b_JSh0, AllowedInstruction i := by
  simp only [b_JSh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_JSh1 : ∀ i ∈ b_JSh1, AllowedInstruction i := by
  simp only [b_JSh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_JSb0 : ∀ i ∈ b_JSb0, AllowedInstruction i := by
  simp only [b_JSb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_JSb1 : ∀ i ∈ b_JSb1, AllowedInstruction i := by
  simp only [b_JSb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_cret00 : ∀ i ∈ b_cret00, AllowedInstruction i := by
  simp only [b_cret00, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_cret01 : ∀ i ∈ b_cret01, AllowedInstruction i := by
  simp only [b_cret01, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_JSa0 : ∀ i ∈ b_JSa0, AllowedInstruction i := by
  simp only [b_JSa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_JSa1 : ∀ i ∈ b_JSa1, AllowedInstruction i := by
  simp only [b_JSa1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SGa0 : ∀ i ∈ b_SGa0, AllowedInstruction i := by
  simp only [b_SGa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SGa1 : ∀ i ∈ b_SGa1, AllowedInstruction i := by
  simp only [b_SGa1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_RHa0 : ∀ i ∈ b_RHa0, AllowedInstruction i := by
  simp only [b_RHa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_BZh0 : ∀ i ∈ b_BZh0, AllowedInstruction i := by
  simp only [b_BZh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_BZh1 : ∀ i ∈ b_BZh1, AllowedInstruction i := by
  simp only [b_BZh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_BZb0 : ∀ i ∈ b_BZb0, AllowedInstruction i := by
  simp only [b_BZb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_BZb1 : ∀ i ∈ b_BZb1, AllowedInstruction i := by
  simp only [b_BZb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_BZa0 : ∀ i ∈ b_BZa0, AllowedInstruction i := by
  simp only [b_BZa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_BCh0 : ∀ i ∈ b_BCh0, AllowedInstruction i := by
  simp only [b_BCh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_BCh1 : ∀ i ∈ b_BCh1, AllowedInstruction i := by
  simp only [b_BCh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_BCb0 : ∀ i ∈ b_BCb0, AllowedInstruction i := by
  simp only [b_BCb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_BCb1 : ∀ i ∈ b_BCb1, AllowedInstruction i := by
  simp only [b_BCb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_BCa0 : ∀ i ∈ b_BCa0, AllowedInstruction i := by
  simp only [b_BCa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SCh0 : ∀ i ∈ b_SCh0, AllowedInstruction i := by
  simp only [b_SCh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SCh1 : ∀ i ∈ b_SCh1, AllowedInstruction i := by
  simp only [b_SCh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SCb0 : ∀ i ∈ b_SCb0, AllowedInstruction i := by
  simp only [b_SCb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SCb1 : ∀ i ∈ b_SCb1, AllowedInstruction i := by
  simp only [b_SCb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SCa0 : ∀ i ∈ b_SCa0, AllowedInstruction i := by
  simp only [b_SCa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_SCa1 : ∀ i ∈ b_SCa1, AllowedInstruction i := by
  simp only [b_SCa1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_ELa0 : ∀ i ∈ b_ELa0, AllowedInstruction i := by
  simp only [b_ELa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MNh0 : ∀ i ∈ b_MNh0, AllowedInstruction i := by
  simp only [b_MNh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MNh1 : ∀ i ∈ b_MNh1, AllowedInstruction i := by
  simp only [b_MNh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MNb0 : ∀ i ∈ b_MNb0, AllowedInstruction i := by
  simp only [b_MNb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MNb1 : ∀ i ∈ b_MNb1, AllowedInstruction i := by
  simp only [b_MNb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_cret10 : ∀ i ∈ b_cret10, AllowedInstruction i := by
  simp only [b_cret10, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_cret11 : ∀ i ∈ b_cret11, AllowedInstruction i := by
  simp only [b_cret11, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MNa0c0 : ∀ i ∈ b_MNa0c0, AllowedInstruction i := by
  simp only [b_MNa0c0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MNa0c1 : ∀ i ∈ b_MNa0c1, AllowedInstruction i := by
  simp only [b_MNa0c1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_fin0 : ∀ i ∈ b_fin0, AllowedInstruction i := by
  simp only [b_fin0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_chain0 : ∀ i ∈ b_chain0, AllowedInstruction i := by
  simp only [b_chain0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_chh0 : ∀ i ∈ b_chh0, AllowedInstruction i := by
  simp only [b_chh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_chh1 : ∀ i ∈ b_chh1, AllowedInstruction i := by
  simp only [b_chh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_chb0c0 : ∀ i ∈ b_chb0c0, AllowedInstruction i := by
  simp only [b_chb0c0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_chb0c1 : ∀ i ∈ b_chb0c1, AllowedInstruction i := by
  simp only [b_chb0c1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FL_h0 : ∀ i ∈ b_FL_h0, AllowedInstruction i := by
  simp only [b_FL_h0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FL_h1 : ∀ i ∈ b_FL_h1, AllowedInstruction i := by
  simp only [b_FL_h1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FL_b0 : ∀ i ∈ b_FL_b0, AllowedInstruction i := by
  simp only [b_FL_b0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FJh0 : ∀ i ∈ b_FJh0, AllowedInstruction i := by
  simp only [b_FJh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FJh1 : ∀ i ∈ b_FJh1, AllowedInstruction i := by
  simp only [b_FJh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FJb0 : ∀ i ∈ b_FJb0, AllowedInstruction i := by
  simp only [b_FJb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FJb1 : ∀ i ∈ b_FJb1, AllowedInstruction i := by
  simp only [b_FJb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FJa0 : ∀ i ∈ b_FJa0, AllowedInstruction i := by
  simp only [b_FJa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FJa1 : ∀ i ∈ b_FJa1, AllowedInstruction i := by
  simp only [b_FJa1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FL_a0 : ∀ i ∈ b_FL_a0, AllowedInstruction i := by
  simp only [b_FL_a0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_FL_a1 : ∀ i ∈ b_FL_a1, AllowedInstruction i := by
  simp only [b_FL_a1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_che0 : ∀ i ∈ b_che0, AllowedInstruction i := by
  simp only [b_che0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WIh0 : ∀ i ∈ b_WIh0, AllowedInstruction i := by
  simp only [b_WIh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WIh1 : ∀ i ∈ b_WIh1, AllowedInstruction i := by
  simp only [b_WIh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WIb0 : ∀ i ∈ b_WIb0, AllowedInstruction i := by
  simp only [b_WIb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WJh0 : ∀ i ∈ b_WJh0, AllowedInstruction i := by
  simp only [b_WJh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WJh1 : ∀ i ∈ b_WJh1, AllowedInstruction i := by
  simp only [b_WJh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WJb0 : ∀ i ∈ b_WJb0, AllowedInstruction i := by
  simp only [b_WJb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WKh0 : ∀ i ∈ b_WKh0, AllowedInstruction i := by
  simp only [b_WKh0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WKh1 : ∀ i ∈ b_WKh1, AllowedInstruction i := by
  simp only [b_WKh1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WKb0 : ∀ i ∈ b_WKb0, AllowedInstruction i := by
  simp only [b_WKb0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WKb1 : ∀ i ∈ b_WKb1, AllowedInstruction i := by
  simp only [b_WKb1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WKa0 : ∀ i ∈ b_WKa0, AllowedInstruction i := by
  simp only [b_WKa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WKa1 : ∀ i ∈ b_WKa1, AllowedInstruction i := by
  simp only [b_WKa1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WJa0 : ∀ i ∈ b_WJa0, AllowedInstruction i := by
  simp only [b_WJa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WJa1 : ∀ i ∈ b_WJa1, AllowedInstruction i := by
  simp only [b_WJa1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_WIa0 : ∀ i ∈ b_WIa0, AllowedInstruction i := by
  simp only [b_WIa0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MS_h0 : ∀ i ∈ b_MS_h0, AllowedInstruction i := by
  simp only [b_MS_h0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MS_h1 : ∀ i ∈ b_MS_h1, AllowedInstruction i := by
  simp only [b_MS_h1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MS_b0 : ∀ i ∈ b_MS_b0, AllowedInstruction i := by
  simp only [b_MS_b0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MS_b1 : ∀ i ∈ b_MS_b1, AllowedInstruction i := by
  simp only [b_MS_b1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MS_a0 : ∀ i ∈ b_MS_a0, AllowedInstruction i := by
  simp only [b_MS_a0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_MS_a1 : ∀ i ∈ b_MS_a1, AllowedInstruction i := by
  simp only [b_MS_a1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_chd0 : ∀ i ∈ b_chd0, AllowedInstruction i := by
  simp only [b_chd0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2, ratN,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)

lemma adm_S_hdr0 : ∀ i ∈ S15P.b_hdr0, AllowedInstruction i := by
  simp only [S15P.b_hdr0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_hdr1 : ∀ i ∈ S15P.b_hdr1, AllowedInstruction i := by
  simp only [S15P.b_hdr1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_hdrPar0 : ∀ i ∈ S15P.b_hdrPar0, AllowedInstruction i := by
  simp only [S15P.b_hdrPar0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_hdrPar1 : ∀ i ∈ S15P.b_hdrPar1, AllowedInstruction i := by
  simp only [S15P.b_hdrPar1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_hdrOrd0 : ∀ i ∈ S15P.b_hdrOrd0, AllowedInstruction i := by
  simp only [S15P.b_hdrOrd0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_hdrCommon0 : ∀ i ∈ S15P.b_hdrCommon0, AllowedInstruction i := by
  simp only [S15P.b_hdrCommon0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_caseTest0 : ∀ i ∈ S15P.b_caseTest0, AllowedInstruction i := by
  simp only [S15P.b_caseTest0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_parLoad0 : ∀ i ∈ S15P.b_parLoad0, AllowedInstruction i := by
  simp only [S15P.b_parLoad0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_parTest0 : ∀ i ∈ S15P.b_parTest0, AllowedInstruction i := by
  simp only [S15P.b_parTest0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_szero0 : ∀ i ∈ S15P.b_szero0, AllowedInstruction i := by
  simp only [S15P.b_szero0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_szeroJmp0 : ∀ i ∈ S15P.b_szeroJmp0, AllowedInstruction i := by
  simp only [S15P.b_szeroJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_spos0 : ∀ i ∈ S15P.b_spos0, AllowedInstruction i := by
  simp only [S15P.b_spos0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_sposJmp0 : ∀ i ∈ S15P.b_sposJmp0, AllowedInstruction i := by
  simp only [S15P.b_sposJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_sord0 : ∀ i ∈ S15P.b_sord0, AllowedInstruction i := by
  simp only [S15P.b_sord0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_setupPre0 : ∀ i ∈ S15P.b_setupPre0, AllowedInstruction i := by
  simp only [S15P.b_setupPre0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_setupHead0 : ∀ i ∈ S15P.b_setupHead0, AllowedInstruction i := by
  simp only [S15P.b_setupHead0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_setupHead1 : ∀ i ∈ S15P.b_setupHead1, AllowedInstruction i := by
  simp only [S15P.b_setupHead1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_setupBody0 : ∀ i ∈ S15P.b_setupBody0, AllowedInstruction i := by
  simp only [S15P.b_setupBody0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_setupJmp0 : ∀ i ∈ S15P.b_setupJmp0, AllowedInstruction i := by
  simp only [S15P.b_setupJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_fixup0 : ∀ i ∈ S15P.b_fixup0, AllowedInstruction i := by
  simp only [S15P.b_fixup0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_backHead0 : ∀ i ∈ S15P.b_backHead0, AllowedInstruction i := by
  simp only [S15P.b_backHead0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_backHead1 : ∀ i ∈ S15P.b_backHead1, AllowedInstruction i := by
  simp only [S15P.b_backHead1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_backBody0 : ∀ i ∈ S15P.b_backBody0, AllowedInstruction i := by
  simp only [S15P.b_backBody0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_backJmp0 : ∀ i ∈ S15P.b_backJmp0, AllowedInstruction i := by
  simp only [S15P.b_backJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_fwd00 : ∀ i ∈ S15P.b_fwd00, AllowedInstruction i := by
  simp only [S15P.b_fwd00, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_fwdHead0 : ∀ i ∈ S15P.b_fwdHead0, AllowedInstruction i := by
  simp only [S15P.b_fwdHead0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_fwdHead1 : ∀ i ∈ S15P.b_fwdHead1, AllowedInstruction i := by
  simp only [S15P.b_fwdHead1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_fwdBody0 : ∀ i ∈ S15P.b_fwdBody0, AllowedInstruction i := by
  simp only [S15P.b_fwdBody0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_fwdJmp0 : ∀ i ∈ S15P.b_fwdJmp0, AllowedInstruction i := by
  simp only [S15P.b_fwdJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_outPre0 : ∀ i ∈ S15P.b_outPre0, AllowedInstruction i := by
  simp only [S15P.b_outPre0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_outHead0 : ∀ i ∈ S15P.b_outHead0, AllowedInstruction i := by
  simp only [S15P.b_outHead0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_outHead1 : ∀ i ∈ S15P.b_outHead1, AllowedInstruction i := by
  simp only [S15P.b_outHead1, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_outBody0 : ∀ i ∈ S15P.b_outBody0, AllowedInstruction i := by
  simp only [S15P.b_outBody0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_S_outJmp0 : ∀ i ∈ S15P.b_outJmp0, AllowedInstruction i := by
  simp only [S15P.b_outJmp0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma adm_Scode : ∀ i ∈ Scode, AllowedInstruction i := by
  unfold Scode
  exact (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app (adm_app adm_S_hdr0 adm_S_hdr1) adm_S_hdrPar0) adm_S_hdrPar1) adm_S_hdrOrd0) adm_S_hdrCommon0) adm_S_caseTest0) adm_S_parLoad0) adm_S_parTest0) adm_S_szero0) adm_S_szeroJmp0) adm_S_spos0) adm_S_sposJmp0) adm_S_sord0) adm_S_setupPre0) adm_S_setupHead0) adm_S_setupHead1) adm_S_setupBody0) adm_S_setupJmp0) adm_S_fixup0) adm_S_backHead0) adm_S_backHead1) adm_S_backBody0) adm_S_backJmp0) adm_S_fwd00) adm_S_fwdHead0) adm_S_fwdHead1) adm_S_fwdBody0) adm_S_fwdJmp0) adm_S_outPre0) adm_S_outHead0) adm_S_outHead1) adm_S_outBody0) adm_S_outJmp0)
lemma adm_suf186 : ∀ i ∈ suf186, AllowedInstruction i := by
  intro i hi; simp [suf186] at hi
lemma adm_suf185 : ∀ i ∈ suf185, AllowedInstruction i := by
  unfold suf185; exact adm_app adm_chd0 adm_suf186
lemma adm_suf184 : ∀ i ∈ suf184, AllowedInstruction i := by
  unfold suf184; exact adm_app adm_MS_a1 adm_suf185
lemma adm_suf183 : ∀ i ∈ suf183, AllowedInstruction i := by
  unfold suf183; exact adm_app adm_MS_a0 adm_suf184
lemma adm_suf182 : ∀ i ∈ suf182, AllowedInstruction i := by
  unfold suf182; exact adm_app adm_MS_b1 adm_suf183
lemma adm_suf181 : ∀ i ∈ suf181, AllowedInstruction i := by
  unfold suf181; exact adm_app adm_MS_b0 adm_suf182
lemma adm_suf180 : ∀ i ∈ suf180, AllowedInstruction i := by
  unfold suf180; exact adm_app adm_MS_h1 adm_suf181
lemma adm_suf179 : ∀ i ∈ suf179, AllowedInstruction i := by
  unfold suf179; exact adm_app adm_MS_h0 adm_suf180
lemma adm_suf178 : ∀ i ∈ suf178, AllowedInstruction i := by
  unfold suf178; exact adm_app adm_WIa0 adm_suf179
lemma adm_suf177 : ∀ i ∈ suf177, AllowedInstruction i := by
  unfold suf177; exact adm_app adm_WJa1 adm_suf178
lemma adm_suf176 : ∀ i ∈ suf176, AllowedInstruction i := by
  unfold suf176; exact adm_app adm_WJa0 adm_suf177
lemma adm_suf175 : ∀ i ∈ suf175, AllowedInstruction i := by
  unfold suf175; exact adm_app adm_WKa1 adm_suf176
lemma adm_suf174 : ∀ i ∈ suf174, AllowedInstruction i := by
  unfold suf174; exact adm_app adm_WKa0 adm_suf175
lemma adm_suf173 : ∀ i ∈ suf173, AllowedInstruction i := by
  unfold suf173; exact adm_app adm_WKb1 adm_suf174
lemma adm_suf172 : ∀ i ∈ suf172, AllowedInstruction i := by
  unfold suf172; exact adm_app adm_WKb0 adm_suf173
lemma adm_suf171 : ∀ i ∈ suf171, AllowedInstruction i := by
  unfold suf171; exact adm_app adm_WKh1 adm_suf172
lemma adm_suf170 : ∀ i ∈ suf170, AllowedInstruction i := by
  unfold suf170; exact adm_app adm_WKh0 adm_suf171
lemma adm_suf169 : ∀ i ∈ suf169, AllowedInstruction i := by
  unfold suf169; exact adm_app adm_WJb0 adm_suf170
lemma adm_suf168 : ∀ i ∈ suf168, AllowedInstruction i := by
  unfold suf168; exact adm_app adm_WJh1 adm_suf169
lemma adm_suf167 : ∀ i ∈ suf167, AllowedInstruction i := by
  unfold suf167; exact adm_app adm_WJh0 adm_suf168
lemma adm_suf166 : ∀ i ∈ suf166, AllowedInstruction i := by
  unfold suf166; exact adm_app adm_WIb0 adm_suf167
lemma adm_suf165 : ∀ i ∈ suf165, AllowedInstruction i := by
  unfold suf165; exact adm_app adm_WIh1 adm_suf166
lemma adm_suf164 : ∀ i ∈ suf164, AllowedInstruction i := by
  unfold suf164; exact adm_app adm_WIh0 adm_suf165
lemma adm_suf163 : ∀ i ∈ suf163, AllowedInstruction i := by
  unfold suf163; exact adm_app adm_che0 adm_suf164
lemma adm_suf162 : ∀ i ∈ suf162, AllowedInstruction i := by
  unfold suf162; exact adm_app adm_FL_a1 adm_suf163
lemma adm_suf161 : ∀ i ∈ suf161, AllowedInstruction i := by
  unfold suf161; exact adm_app adm_FL_a0 adm_suf162
lemma adm_suf160 : ∀ i ∈ suf160, AllowedInstruction i := by
  unfold suf160; exact adm_app adm_FJa1 adm_suf161
lemma adm_suf159 : ∀ i ∈ suf159, AllowedInstruction i := by
  unfold suf159; exact adm_app adm_FJa0 adm_suf160
lemma adm_suf158 : ∀ i ∈ suf158, AllowedInstruction i := by
  unfold suf158; exact adm_app adm_FJb1 adm_suf159
lemma adm_suf157 : ∀ i ∈ suf157, AllowedInstruction i := by
  unfold suf157; exact adm_app adm_FJb0 adm_suf158
lemma adm_suf156 : ∀ i ∈ suf156, AllowedInstruction i := by
  unfold suf156; exact adm_app adm_FJh1 adm_suf157
lemma adm_suf155 : ∀ i ∈ suf155, AllowedInstruction i := by
  unfold suf155; exact adm_app adm_FJh0 adm_suf156
lemma adm_suf154 : ∀ i ∈ suf154, AllowedInstruction i := by
  unfold suf154; exact adm_app adm_FL_b0 adm_suf155
lemma adm_suf153 : ∀ i ∈ suf153, AllowedInstruction i := by
  unfold suf153; exact adm_app adm_FL_h1 adm_suf154
lemma adm_suf152 : ∀ i ∈ suf152, AllowedInstruction i := by
  unfold suf152; exact adm_app adm_FL_h0 adm_suf153
lemma adm_suf151 : ∀ i ∈ suf151, AllowedInstruction i := by
  unfold suf151; exact adm_app adm_chb0c1 adm_suf152
lemma adm_suf150 : ∀ i ∈ suf150, AllowedInstruction i := by
  unfold suf150; exact adm_app adm_chb0c0 adm_suf151
lemma adm_suf149 : ∀ i ∈ suf149, AllowedInstruction i := by
  unfold suf149; exact adm_app adm_chh1 adm_suf150
lemma adm_suf148 : ∀ i ∈ suf148, AllowedInstruction i := by
  unfold suf148; exact adm_app adm_chh0 adm_suf149
lemma adm_suf147 : ∀ i ∈ suf147, AllowedInstruction i := by
  unfold suf147; exact adm_app adm_chain0 adm_suf148
lemma adm_suf146 : ∀ i ∈ suf146, AllowedInstruction i := by
  unfold suf146; exact adm_app adm_fin0 adm_suf147
lemma adm_suf145 : ∀ i ∈ suf145, AllowedInstruction i := by
  unfold suf145; exact adm_app adm_MNa0c1 adm_suf146
lemma adm_suf144 : ∀ i ∈ suf144, AllowedInstruction i := by
  unfold suf144; exact adm_app adm_MNa0c0 adm_suf145
lemma adm_suf143 : ∀ i ∈ suf143, AllowedInstruction i := by
  unfold suf143; exact adm_app adm_cret11 adm_suf144
lemma adm_suf142 : ∀ i ∈ suf142, AllowedInstruction i := by
  unfold suf142; exact adm_app adm_cret10 adm_suf143
lemma adm_suf141 : ∀ i ∈ suf141, AllowedInstruction i := by
  unfold suf141; exact adm_app adm_MNb1 adm_suf142
lemma adm_suf140 : ∀ i ∈ suf140, AllowedInstruction i := by
  unfold suf140; exact adm_app adm_MNb0 adm_suf141
lemma adm_suf139 : ∀ i ∈ suf139, AllowedInstruction i := by
  unfold suf139; exact adm_app adm_MNh1 adm_suf140
lemma adm_suf138 : ∀ i ∈ suf138, AllowedInstruction i := by
  unfold suf138; exact adm_app adm_MNh0 adm_suf139
lemma adm_suf137 : ∀ i ∈ suf137, AllowedInstruction i := by
  unfold suf137; exact adm_app adm_ELa0 adm_suf138
lemma adm_suf136 : ∀ i ∈ suf136, AllowedInstruction i := by
  unfold suf136; exact adm_app adm_SCa1 adm_suf137
lemma adm_suf135 : ∀ i ∈ suf135, AllowedInstruction i := by
  unfold suf135; exact adm_app adm_SCa0 adm_suf136
lemma adm_suf134 : ∀ i ∈ suf134, AllowedInstruction i := by
  unfold suf134; exact adm_app adm_SCb1 adm_suf135
lemma adm_suf133 : ∀ i ∈ suf133, AllowedInstruction i := by
  unfold suf133; exact adm_app adm_SCb0 adm_suf134
lemma adm_suf132 : ∀ i ∈ suf132, AllowedInstruction i := by
  unfold suf132; exact adm_app adm_SCh1 adm_suf133
lemma adm_suf131 : ∀ i ∈ suf131, AllowedInstruction i := by
  unfold suf131; exact adm_app adm_SCh0 adm_suf132
lemma adm_suf130 : ∀ i ∈ suf130, AllowedInstruction i := by
  unfold suf130; exact adm_app adm_BCa0 adm_suf131
lemma adm_suf129 : ∀ i ∈ suf129, AllowedInstruction i := by
  unfold suf129; exact adm_app adm_BCb1 adm_suf130
lemma adm_suf128 : ∀ i ∈ suf128, AllowedInstruction i := by
  unfold suf128; exact adm_app adm_BCb0 adm_suf129
lemma adm_suf127 : ∀ i ∈ suf127, AllowedInstruction i := by
  unfold suf127; exact adm_app adm_BCh1 adm_suf128
lemma adm_suf126 : ∀ i ∈ suf126, AllowedInstruction i := by
  unfold suf126; exact adm_app adm_BCh0 adm_suf127
lemma adm_suf125 : ∀ i ∈ suf125, AllowedInstruction i := by
  unfold suf125; exact adm_app adm_BZa0 adm_suf126
lemma adm_suf124 : ∀ i ∈ suf124, AllowedInstruction i := by
  unfold suf124; exact adm_app adm_BZb1 adm_suf125
lemma adm_suf123 : ∀ i ∈ suf123, AllowedInstruction i := by
  unfold suf123; exact adm_app adm_BZb0 adm_suf124
lemma adm_suf122 : ∀ i ∈ suf122, AllowedInstruction i := by
  unfold suf122; exact adm_app adm_BZh1 adm_suf123
lemma adm_suf121 : ∀ i ∈ suf121, AllowedInstruction i := by
  unfold suf121; exact adm_app adm_BZh0 adm_suf122
lemma adm_suf120 : ∀ i ∈ suf120, AllowedInstruction i := by
  unfold suf120; exact adm_app adm_RHa0 adm_suf121
lemma adm_suf119 : ∀ i ∈ suf119, AllowedInstruction i := by
  unfold suf119; exact adm_app adm_SGa1 adm_suf120
lemma adm_suf118 : ∀ i ∈ suf118, AllowedInstruction i := by
  unfold suf118; exact adm_app adm_SGa0 adm_suf119
lemma adm_suf117 : ∀ i ∈ suf117, AllowedInstruction i := by
  unfold suf117; exact adm_app adm_JSa1 adm_suf118
lemma adm_suf116 : ∀ i ∈ suf116, AllowedInstruction i := by
  unfold suf116; exact adm_app adm_JSa0 adm_suf117
lemma adm_suf115 : ∀ i ∈ suf115, AllowedInstruction i := by
  unfold suf115; exact adm_app adm_cret01 adm_suf116
lemma adm_suf114 : ∀ i ∈ suf114, AllowedInstruction i := by
  unfold suf114; exact adm_app adm_cret00 adm_suf115
lemma adm_suf113 : ∀ i ∈ suf113, AllowedInstruction i := by
  unfold suf113; exact adm_app adm_JSb1 adm_suf114
lemma adm_suf112 : ∀ i ∈ suf112, AllowedInstruction i := by
  unfold suf112; exact adm_app adm_JSb0 adm_suf113
lemma adm_suf111 : ∀ i ∈ suf111, AllowedInstruction i := by
  unfold suf111; exact adm_app adm_JSh1 adm_suf112
lemma adm_suf110 : ∀ i ∈ suf110, AllowedInstruction i := by
  unfold suf110; exact adm_app adm_JSh0 adm_suf111
lemma adm_suf109 : ∀ i ∈ suf109, AllowedInstruction i := by
  unfold suf109; exact adm_app adm_SGb0 adm_suf110
lemma adm_suf108 : ∀ i ∈ suf108, AllowedInstruction i := by
  unfold suf108; exact adm_app adm_SGh1 adm_suf109
lemma adm_suf107 : ∀ i ∈ suf107, AllowedInstruction i := by
  unfold suf107; exact adm_app adm_SGh0 adm_suf108
lemma adm_suf106 : ∀ i ∈ suf106, AllowedInstruction i := by
  unfold suf106; exact adm_app adm_RHb0 adm_suf107
lemma adm_suf105 : ∀ i ∈ suf105, AllowedInstruction i := by
  unfold suf105; exact adm_app adm_RHh1 adm_suf106
lemma adm_suf104 : ∀ i ∈ suf104, AllowedInstruction i := by
  unfold suf104; exact adm_app adm_RHh0 adm_suf105
lemma adm_suf103 : ∀ i ∈ suf103, AllowedInstruction i := by
  unfold suf103; exact adm_app adm_ELb0 adm_suf104
lemma adm_suf102 : ∀ i ∈ suf102, AllowedInstruction i := by
  unfold suf102; exact adm_app adm_ELh1 adm_suf103
lemma adm_suf101 : ∀ i ∈ suf101, AllowedInstruction i := by
  unfold suf101; exact adm_app adm_ELh0 adm_suf102
lemma adm_suf100 : ∀ i ∈ suf100, AllowedInstruction i := by
  unfold suf100; exact adm_app adm_DLa0 adm_suf101
lemma adm_suf99 : ∀ i ∈ suf99, AllowedInstruction i := by
  unfold suf99; exact adm_app adm_PWa1 adm_suf100
lemma adm_suf98 : ∀ i ∈ suf98, AllowedInstruction i := by
  unfold suf98; exact adm_app adm_PWa0 adm_suf99
lemma adm_suf97 : ∀ i ∈ suf97, AllowedInstruction i := by
  unfold suf97; exact adm_app adm_PWb1 adm_suf98
lemma adm_suf96 : ∀ i ∈ suf96, AllowedInstruction i := by
  unfold suf96; exact adm_app adm_PWb0 adm_suf97
lemma adm_suf95 : ∀ i ∈ suf95, AllowedInstruction i := by
  unfold suf95; exact adm_app adm_PWh1 adm_suf96
lemma adm_suf94 : ∀ i ∈ suf94, AllowedInstruction i := by
  unfold suf94; exact adm_app adm_PWh0 adm_suf95
lemma adm_suf93 : ∀ i ∈ suf93, AllowedInstruction i := by
  unfold suf93; exact adm_app adm_DLb0c1 adm_suf94
lemma adm_suf92 : ∀ i ∈ suf92, AllowedInstruction i := by
  unfold suf92; exact adm_app adm_DLb0c0 adm_suf93
lemma adm_suf91 : ∀ i ∈ suf91, AllowedInstruction i := by
  unfold suf91; exact adm_app adm_DLh1 adm_suf92
lemma adm_suf90 : ∀ i ∈ suf90, AllowedInstruction i := by
  unfold suf90; exact adm_app adm_DLh0 adm_suf91
lemma adm_suf89 : ∀ i ∈ suf89, AllowedInstruction i := by
  unfold suf89; exact adm_app adm_HMIa0 adm_suf90
lemma adm_suf88 : ∀ i ∈ suf88, AllowedInstruction i := by
  unfold suf88; exact adm_app adm_HMIb1 adm_suf89
lemma adm_suf87 : ∀ i ∈ suf87, AllowedInstruction i := by
  unfold suf87; exact adm_app adm_HMIb0 adm_suf88
lemma adm_suf86 : ∀ i ∈ suf86, AllowedInstruction i := by
  unfold suf86; exact adm_app adm_HMIh1 adm_suf87
lemma adm_suf85 : ∀ i ∈ suf85, AllowedInstruction i := by
  unfold suf85; exact adm_app adm_HMIh0 adm_suf86
lemma adm_suf84 : ∀ i ∈ suf84, AllowedInstruction i := by
  unfold suf84; exact adm_app adm_RXa0 adm_suf85
lemma adm_suf83 : ∀ i ∈ suf83, AllowedInstruction i := by
  unfold suf83; exact adm_app adm_RXb1 adm_suf84
lemma adm_suf82 : ∀ i ∈ suf82, AllowedInstruction i := by
  unfold suf82; exact adm_app adm_RXb0 adm_suf83
lemma adm_suf81 : ∀ i ∈ suf81, AllowedInstruction i := by
  unfold suf81; exact adm_app adm_RXh1 adm_suf82
lemma adm_suf80 : ∀ i ∈ suf80, AllowedInstruction i := by
  unfold suf80; exact adm_app adm_RXh0 adm_suf81
lemma adm_suf79 : ∀ i ∈ suf79, AllowedInstruction i := by
  unfold suf79; exact adm_app adm_NMa0 adm_suf80
lemma adm_suf78 : ∀ i ∈ suf78, AllowedInstruction i := by
  unfold suf78; exact adm_app adm_NMb1 adm_suf79
lemma adm_suf77 : ∀ i ∈ suf77, AllowedInstruction i := by
  unfold suf77; exact adm_app adm_NMb0 adm_suf78
lemma adm_suf76 : ∀ i ∈ suf76, AllowedInstruction i := by
  unfold suf76; exact adm_app adm_NMh1 adm_suf77
lemma adm_suf75 : ∀ i ∈ suf75, AllowedInstruction i := by
  unfold suf75; exact adm_app adm_NMh0 adm_suf76
lemma adm_suf74 : ∀ i ∈ suf74, AllowedInstruction i := by
  unfold suf74; exact adm_app adm_parE0 adm_suf75
lemma adm_suf73 : ∀ i ∈ suf73, AllowedInstruction i := by
  unfold suf73; exact adm_app adm_parD0 adm_suf74
lemma adm_suf72 : ∀ i ∈ suf72, AllowedInstruction i := by
  unfold suf72; exact adm_app adm_parC0 adm_suf73
lemma adm_suf71 : ∀ i ∈ suf71, AllowedInstruction i := by
  unfold suf71; exact adm_app adm_parB0c1 adm_suf72
lemma adm_suf70 : ∀ i ∈ suf70, AllowedInstruction i := by
  unfold suf70; exact adm_app adm_parB0c0 adm_suf71
lemma adm_suf69 : ∀ i ∈ suf69, AllowedInstruction i := by
  unfold suf69; exact adm_app adm_STa0c1 adm_suf70
lemma adm_suf68 : ∀ i ∈ suf68, AllowedInstruction i := by
  unfold suf68; exact adm_app adm_STa0c0 adm_suf69
lemma adm_suf67 : ∀ i ∈ suf67, AllowedInstruction i := by
  unfold suf67; exact adm_app adm_RSa1 adm_suf68
lemma adm_suf66 : ∀ i ∈ suf66, AllowedInstruction i := by
  unfold suf66; exact adm_app adm_RSa0c3 adm_suf67
lemma adm_suf65 : ∀ i ∈ suf65, AllowedInstruction i := by
  unfold suf65; exact adm_app adm_RSa0c2 adm_suf66
lemma adm_suf64 : ∀ i ∈ suf64, AllowedInstruction i := by
  unfold suf64; exact adm_app adm_RSa0c1 adm_suf65
lemma adm_suf63 : ∀ i ∈ suf63, AllowedInstruction i := by
  unfold suf63; exact adm_app adm_RSa0c0 adm_suf64
lemma adm_suf62 : ∀ i ∈ suf62, AllowedInstruction i := by
  unfold suf62; exact adm_app adm_RSb1 adm_suf63
lemma adm_suf61 : ∀ i ∈ suf61, AllowedInstruction i := by
  unfold suf61; exact adm_app adm_RSb0 adm_suf62
lemma adm_suf60 : ∀ i ∈ suf60, AllowedInstruction i := by
  unfold suf60; exact adm_app adm_RSh1 adm_suf61
lemma adm_suf59 : ∀ i ∈ suf59, AllowedInstruction i := by
  unfold suf59; exact adm_app adm_RSh0 adm_suf60
lemma adm_suf58 : ∀ i ∈ suf58, AllowedInstruction i := by
  unfold suf58; exact adm_app adm_STb0c1 adm_suf59
lemma adm_suf57 : ∀ i ∈ suf57, AllowedInstruction i := by
  unfold suf57; exact adm_app adm_STb0c0 adm_suf58
lemma adm_suf56 : ∀ i ∈ suf56, AllowedInstruction i := by
  unfold suf56; exact adm_app adm_STh1 adm_suf57
lemma adm_suf55 : ∀ i ∈ suf55, AllowedInstruction i := by
  unfold suf55; exact adm_app adm_STh0 adm_suf56
lemma adm_suf54 : ∀ i ∈ suf54, AllowedInstruction i := by
  unfold suf54; exact adm_app adm_CPa0c1 adm_suf55
lemma adm_suf53 : ∀ i ∈ suf53, AllowedInstruction i := by
  unfold suf53; exact adm_app adm_CPa0c0 adm_suf54
lemma adm_suf52 : ∀ i ∈ suf52, AllowedInstruction i := by
  unfold suf52; exact adm_app adm_CPb1 adm_suf53
lemma adm_suf51 : ∀ i ∈ suf51, AllowedInstruction i := by
  unfold suf51; exact adm_app adm_CPb0 adm_suf52
lemma adm_suf50 : ∀ i ∈ suf50, AllowedInstruction i := by
  unfold suf50; exact adm_app adm_CPh1 adm_suf51
lemma adm_suf49 : ∀ i ∈ suf49, AllowedInstruction i := by
  unfold suf49; exact adm_app adm_CPh0 adm_suf50
lemma adm_suf48 : ∀ i ∈ suf48, AllowedInstruction i := by
  unfold suf48; exact adm_app adm_SQa0 adm_suf49
lemma adm_suf47 : ∀ i ∈ suf47, AllowedInstruction i := by
  unfold suf47; exact adm_app adm_SQb1 adm_suf48
lemma adm_suf46 : ∀ i ∈ suf46, AllowedInstruction i := by
  unfold suf46; exact adm_app adm_SQb0 adm_suf47
lemma adm_suf45 : ∀ i ∈ suf45, AllowedInstruction i := by
  unfold suf45; exact adm_app adm_SQh1 adm_suf46
lemma adm_suf44 : ∀ i ∈ suf44, AllowedInstruction i := by
  unfold suf44; exact adm_app adm_SQh0 adm_suf45
lemma adm_suf43 : ∀ i ∈ suf43, AllowedInstruction i := by
  unfold suf43; exact adm_app adm_pro0 adm_suf44
lemma adm_suf42 : ∀ i ∈ suf42, AllowedInstruction i := by
  unfold suf42; exact adm_app adm_CVa1 adm_suf43
lemma adm_suf41 : ∀ i ∈ suf41, AllowedInstruction i := by
  unfold suf41; exact adm_app adm_CVa0 adm_suf42
lemma adm_suf40 : ∀ i ∈ suf40, AllowedInstruction i := by
  unfold suf40; exact adm_app adm_CVb1 adm_suf41
lemma adm_suf39 : ∀ i ∈ suf39, AllowedInstruction i := by
  unfold suf39; exact adm_app adm_CVb0 adm_suf40
lemma adm_suf38 : ∀ i ∈ suf38, AllowedInstruction i := by
  unfold suf38; exact adm_app adm_CVh1 adm_suf39
lemma adm_suf37 : ∀ i ∈ suf37, AllowedInstruction i := by
  unfold suf37; exact adm_app adm_CVh0 adm_suf38
lemma adm_suf36 : ∀ i ∈ suf36, AllowedInstruction i := by
  unfold suf36; exact adm_app adm_after0 adm_suf37
lemma adm_suf2 : ∀ i ∈ suf2, AllowedInstruction i := by
  unfold suf2; exact adm_app adm_Scode adm_suf36
lemma adm_suf1 : ∀ i ∈ suf1, AllowedInstruction i := by
  unfold suf1; exact adm_app adm_start1 adm_suf2
lemma adm_suf0 : ∀ i ∈ suf0, AllowedInstruction i := by
  unfold suf0; exact adm_app adm_start0 adm_suf1
theorem prog_adm : Admissible prog := by
  unfold Admissible prog
  exact adm_suf0
end Adm

end TFIMPhaseDiagram.Classical.M11


