-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.exists_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:54:23.381861+00:00
-- url     : https://prove2.me/submissions/b1f7493a-a4ad-4b80-a217-956b5f161609

import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_47.hex_93.Def_Nikodym_LowerBound_InterpolationCut
import Theorems.hex_70.hex_12.Thm_Nikodym_LowerBound_PrivateFamily_add_smul_notMem_anchors
import Theorems.hex_4d.hex_70.Thm_Nikodym_LowerBound_PrivateFamily_card_mul_choose_le_sum_jetDim
import Theorems.hex_f1.hex_0d.Thm_Nikodym_LowerBound_PrivateFamily_lineIdeal_ne_top
import Theorems.hex_37.hex_5b.Thm_Nikodym_LowerBound_exists_omitted_conditions
import Theorems.hex_e5.hex_2b.Thm_Nikodym_LowerBound_hilbert_gap
import Theorems.hex_ff.hex_1f.Thm_Nikodym_LowerBound_lineIdeal_ne_top
import Theorems.hex_79.hex_cc.Thm_Nikodym_LowerBound_mem_lineIdeal_of_jets_restrictTotalDegree
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ} {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable {E : Type*} [Fintype E]
open Nikodym.LowerBound.PrivateFamily
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (H : AlgebraInterface K d) (P : PrivateFamily F d E)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime) (hd : 2 ≤ d) (hk : 1 ≤ quotDim I)
    (hIP : ∀ e, I ≤ P.lineIdeal (K := K) e) [Nonempty E] {r : ℕ}
    (hr : 8 * d ^ 2 ≤ r) (hrq : r ≤ Fintype.card F)
    (hL : 8 * d ^ 2 * (degree I * Fintype.card F ^ quotDim I) < r * Fintype.card E) :
    ∃ g : MvPolynomial (Fin d) K, g ∉ I ∧ g.totalDegree ≤ r * (Fintype.card F - 1) - 1 ∧
      (∀ e, g ∈ P.lineIdeal (K := K) e) ∧ I ⊔ Ideal.span {g} ≠ ⊤ := by
  set q := Fintype.card F
  have hdd : 4 ≤ d ^ 2 := by nlinarith
  have hr1 : 1 ≤ r := by omega
  have hq : 2 ≤ q := by omega
  set k := quotDim I
  set c := (r + k - 1).choose k
  set M := degree I * q ^ k
  set L := Fintype.card E
  have hc : 0 < c := Nat.choose_pos (by omega)
  have hsum : L * c ≤ ∑ b ∈ P.anchors, jetDim I (liftPt b) r :=
    P.card_mul_choose_le_sum_jetDim H hI hIP hr1
  have hgap := hilbert_gap H hI hd hk hq hr hrq
  have h4 : 4 * d ^ 2 * M < r * L :=
    lt_of_le_of_lt (Nat.mul_le_mul_right M (Nat.mul_le_mul_right _ (by norm_num))) hL
  have hlt : hilbert I (q * (r - 1) + d * (q - 1)) <
      hilbert I (r * (q - 1) - 1) + ∑ b ∈ P.anchors, jetDim I (liftPt b) r := by
    refine Nat.lt_of_mul_lt_mul_left (a := r) ?_
    rw [mul_add]
    refine hgap.trans_lt (Nat.add_lt_add_left ?_ _)
    calc 4 * d ^ 2 * M * c < r * L * c := Nat.mul_lt_mul_of_pos_right h4 hc
      _ = r * (L * c) := mul_assoc _ _ _
      _ ≤ r * ∑ b ∈ P.anchors, jetDim I (liftPt b) r := Nat.mul_le_mul_left r hsum
  obtain ⟨g, hgT, hgI, hgjet⟩ :=
    exists_omitted_conditions I r P.anchors (r * (q - 1) - 1) hlt
  have hrq1 : 1 ≤ r * (q - 1) := Nat.mul_pos hr1 (by omega)
  have hline : ∀ e, g ∈ P.lineIdeal (K := K) e := fun e ↦
    mem_lineIdeal_of_jets_restrictTotalDegree (P.b e) (P.v e) (hIP e) r hgT hrq1
      fun a ha ↦ hgjet _ (P.add_smul_notMem_anchors e ha)
  refine ⟨g, hgI, mem_restrictTotalDegree_iff.mp hgT, hline, fun htop ↦ ?_⟩
  obtain ⟨e⟩ := ‹Nonempty E›
  refine P.lineIdeal_ne_top (K := K) e (top_le_iff.mp ?_)
  rw [← htop]
  exact sup_le (hIP e) ((Ideal.span_le).mpr (Set.singleton_subset_iff.mpr (hline e)))
end Nikodym.LowerBound.PrivateFamily
