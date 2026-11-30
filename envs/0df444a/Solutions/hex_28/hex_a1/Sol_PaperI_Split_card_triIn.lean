-- Prove2me | solution 1 for PaperI.Split.card_triIn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:53:26.32071+00:00
-- url     : https://prove2.me/submissions/8ef1f698-d547-4ed4-9a16-7badcb8d809c

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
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
namespace PaperI.Split
theorem _root_.solution (S : Finset (Fin G.p)) :
    (Finset.univ.filter (fun t : CliqueTri G =>
        t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S)).card = S.card.choose 3 := by
  have h_card_triples : Finset.card (Finset.filter (fun t : Fin G.p × Fin G.p × Fin G.p => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2) (Finset.univ : Finset (Fin G.p × Fin G.p × Fin G.p))) = Finset.card (Finset.powersetCard 3 S) := by
    refine' Finset.card_bij ( fun t ht => { t.1, t.2.1, t.2.2 } ) _ _ _ <;> simp +decide [ Finset.mem_powersetCard ];
    · grind;
    · simp +contextual [ Finset.Subset.antisymm_iff, Finset.subset_iff ];
      grind;
    · intro b hb hb'; rw [ Finset.card_eq_three ] at hb'; obtain ⟨ a, b, c, ha, hb, hc, hab, hbc, hca ⟩ := hb'; simp_all +decide [ Finset.subset_iff ] ;
      grind +splitImp;
  convert h_card_triples using 1;
  · rw [ ← Finset.card_image_of_injective _ Subtype.coe_injective ] ; congr ; ext ; aesop;
  · rw [ Finset.card_powersetCard ]
end PaperI.Split
