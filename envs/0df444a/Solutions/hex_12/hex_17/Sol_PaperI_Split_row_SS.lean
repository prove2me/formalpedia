-- Prove2me | solution 1 for PaperI.Split.row_SS
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:54:23.395658+00:00
-- url     : https://prove2.me/submissions/eea633b4-f324-4432-922c-6123359e6f38

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_73.hex_64.Thm_PaperI_Split_card_triIn_through_edge
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
set_option maxHeartbeats 1600000
namespace PaperI.Split
theorem _root_.solution (S : Finset (Fin G.p)) (α γ : ℝ) (e : CliqueEdge G)
    (he : e.val.1 ∈ S ∧ e.val.2 ∈ S) :
    (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)),
        (if (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S) then α else γ))
      = α * ((S.card : ℝ) - 2) + γ * ((G.p : ℝ) - S.card) := by
  set_option backward.isDefEq.respectTransparency false in
  -- By definition of $aS$, we know that
  have h_aS : (∑ t ∈ Finset.univ.filter (fun t : CliqueTri G => edgeMem G (Sum.inl e) (Sum.inl t) ∧ (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S)), 1) = S.card - 2 := by
    convert card_triIn_through_edge G S e he using 1;
    norm_num;
  have h_card : (Finset.univ.filter (fun t : CliqueTri G => edgeMem G (Sum.inl e) (Sum.inl t))).card = G.p - 2 := by
    -- Let's count the number of clique triangles containing the edge $e$.
    have h_count : Finset.card (Finset.filter (fun t : Fin G.p × Fin G.p × Fin G.p => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ (t.1 = e.val.1 ∧ t.2.1 = e.val.2 ∨ t.1 = e.val.1 ∧ t.2.2 = e.val.2 ∨ t.2.1 = e.val.1 ∧ t.2.2 = e.val.2)) (Finset.univ : Finset (Fin G.p × Fin G.p × Fin G.p))) = G.p - 2 := by
      rcases e with ⟨ ⟨ i, j ⟩, hij ⟩ ; simp +decide [ Finset.filter_or, Finset.filter_and, hij ] ;
      rw [ show ( Finset.filter ( fun a : Fin G.p × Fin G.p × Fin G.p => a.1 < a.2.1 ) Finset.univ ∩ ( Finset.filter ( fun a : Fin G.p × Fin G.p × Fin G.p => a.2.1 < a.2.2 ) Finset.univ ∩ ( Finset.filter ( fun a : Fin G.p × Fin G.p × Fin G.p => a.1 = i ) Finset.univ ∩ Finset.filter ( fun a : Fin G.p × Fin G.p × Fin G.p => a.2.1 = j ) Finset.univ ∪ ( Finset.filter ( fun a : Fin G.p × Fin G.p × Fin G.p => a.1 = i ) Finset.univ ∩ Finset.filter ( fun a : Fin G.p × Fin G.p × Fin G.p => a.2.2 = j ) Finset.univ ∪ Finset.filter ( fun a : Fin G.p × Fin G.p × Fin G.p => a.2.1 = i ) Finset.univ ∩ Finset.filter ( fun a : Fin G.p × Fin G.p × Fin G.p => a.2.2 = j ) Finset.univ ) ) ) ) = Finset.image ( fun k : Fin G.p => ( i, j, k ) ) ( Finset.Ioi j ) ∪ Finset.image ( fun k : Fin G.p => ( i, k, j ) ) ( Finset.Ioo i j ) ∪ Finset.image ( fun k : Fin G.p => ( k, i, j ) ) ( Finset.Iio i ) from ?_ ];
      · rw [ Finset.card_union_of_disjoint, Finset.card_union_of_disjoint ] <;> norm_num [ Finset.card_image_of_injective, Function.Injective ];
        · grind +splitIndPred;
        · rw [ Finset.disjoint_left ] ; aesop;
        · constructor <;> rw [ Finset.disjoint_left ] <;> aesop;
      · grind;
    convert h_count using 1;
    refine' Finset.card_bij ( fun t ht => t.val ) _ _ _ <;> simp +decide [ edgeMem ]; all_goals grind;
  have h_card_S : S.card ≥ 2 := by
    exact Finset.one_lt_card.2 ⟨ _, he.1, _, he.2, ne_of_lt e.2 ⟩
  have h_card_G : S.card ≤ G.p := by
    exact le_trans ( Finset.card_le_univ _ ) ( by norm_num )
  have h_card_Gp : (G.p - 2 : ℕ) = (G.p : ℝ) - 2 := by
    rw [ Nat.cast_sub ] <;> norm_num ; linarith
  have h_card_Sp : (S.card - 2 : ℕ) = (S.card : ℝ) - 2 := by
    rw [ Nat.cast_sub ] <;> norm_num ; linarith;
  simp_all +decide [ Finset.sum_ite ];
  simp_all +decide [ Finset.filter_filter, mul_comm ];
  rw [ show ( Finset.filter ( fun t : CliqueTri G => G.edgeMem ( Sum.inl e ) ( Sum.inl t ) ∧ ( ( t.val.1 ∈ S → t.val.2.1 ∈ S → t.val.2.2 ∉ S ) ) ) Finset.univ ) = Finset.filter ( fun t : CliqueTri G => G.edgeMem ( Sum.inl e ) ( Sum.inl t ) ) Finset.univ \ Finset.filter ( fun t : CliqueTri G => G.edgeMem ( Sum.inl e ) ( Sum.inl t ) ∧ ( t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S ) ) Finset.univ from ?_, Finset.card_sdiff ];
  · rw [ Nat.cast_sub ];
    · rw [ show ( Finset.filter ( fun t : CliqueTri G => G.edgeMem ( Sum.inl e ) ( Sum.inl t ) ∧ ( t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S ) ) Finset.univ ∩ Finset.filter ( fun t : CliqueTri G => G.edgeMem ( Sum.inl e ) ( Sum.inl t ) ) Finset.univ ) = Finset.filter ( fun t : CliqueTri G => G.edgeMem ( Sum.inl e ) ( Sum.inl t ) ∧ ( t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S ) ) Finset.univ from Finset.inter_eq_left.mpr fun x hx => by aesop ] ; aesop;
    · exact Finset.card_le_card fun x hx => by aesop;
  · grind
end PaperI.Split
