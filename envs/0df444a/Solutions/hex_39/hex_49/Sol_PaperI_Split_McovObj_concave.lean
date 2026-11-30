-- Prove2me | solution 1 for PaperI.Split.McovObj_concave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:52:56.977535+00:00
-- url     : https://prove2.me/submissions/e0006d4f-3f61-46ed-8c8e-9007e4ba658e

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
theorem _root_.solution {ι' : Type*} (t : Finset ι') (lam : ι' → ℝ)
    (cs : ι' → CliqueEdge G → ℝ) (c : CliqueEdge G → ℝ)
    (hne : ∃ z, ResidualCover G z)
    (hlam : ∀ i ∈ t, 0 ≤ lam i)
    (hc : ∀ e, c e = ∑ i ∈ t, lam i * cs i e) :
    (∑ i ∈ t, lam i * McovObj G (cs i)) ≤ McovObj G c := by
  refine' le_csInf _ _;
  · exact ⟨ _, ⟨ hne.choose, hne.choose_spec, rfl ⟩ ⟩;
  · rintro _ ⟨ z, hz, rfl ⟩
    have h_bdd : ∀ i ∈ t, McovObj G (cs i) ≤ ∑ e, cs i e * z e := by
      exact fun i hi => csInf_le ⟨ ∑ e, Min.min ( cs i e ) 0, by rintro x ⟨ w, hw, rfl ⟩ ; exact Finset.sum_le_sum fun e _ => by cases le_or_gt 0 ( cs i e ) <;> nlinarith [ hw.1 e, min_le_left ( cs i e ) 0, min_le_right ( cs i e ) 0 ] ⟩ ⟨ z, hz, rfl ⟩
    generalize_proofs at *;
    convert Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ( h_bdd i hi ) ( hlam i hi ) using 1;
    simp +decide only [hc, sum_mul, Finset.mul_sum _ _ _];
    exact Finset.sum_comm.trans ( Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring )
end PaperI.Split
