-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.weight_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:49:44.279951+00:00
-- url     : https://prove2.me/submissions/8c3a6e20-415a-44c0-bf86-9ebda1e89cf9

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_40.hex_81.Thm_GlobalTheory_CompanionTheory_OrbitCount_wt_invariant
import Theorems.hex_b2.hex_62.Thm_GlobalTheory_CompanionTheory_OrbitCount_out_invariant
import Theorems.hex_3f.hex_98.Thm_GlobalTheory_CompanionTheory_OrbitCount_exists_rep
import Theorems.hex_11.hex_7e.Thm_GlobalTheory_CompanionTheory_OrbitCount_fiber_eq_orbit
import Theorems.hex_e1.hex_f1.Thm_GlobalTheory_CompanionTheory_OrbitCount_ncard_orbit
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
variable {Z L : Subgroup H} {Δ M : Subgroup (H × H)}
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution {C : Subgroup H} (hΔ : ∀ g, g ∈ Δ ↔ g.1 = g.2 ∧ g.1 ∈ Z)
    (hM : ∀ g, g ∈ M ↔ g.1 ∈ L ∧ g.2 ∈ L)
    (h1 : ∀ x : H, Z ⊓ cj L x ≤ C ∧ (Z ⊓ cj L x).relIndex C ≠ 0)
    (h2 : ∀ t ∈ Z, ∀ c ∈ C, t * c * t⁻¹ ∈ C)
    (Q : DoubleCoset.Quotient (Δ : Set (H × H)) (M : Set (H × H))) :
    (lift Z L Δ M (proj Z L Δ M Q) ⁻¹' {Q}).Finite ∧
      wt Z L C (Quotient.out Q) = (Z ⊓ cj L (Quotient.out (proj Z L Δ M Q))).relIndex C *
        Nat.card (lift Z L Δ M (proj Z L Δ M Q) ⁻¹' {Q}) := by
  obtain ⟨h, hh⟩ := exists_rep (Z := Z) (L := L) hΔ hM Q
  have hw := out_invariant hΔ hM (wt Z L C)
    (fun t ht l hl l' hl' x h => wt_invariant h2 ht hl hl' x h) (Quotient.out (proj Z L Δ M Q), h)
  rw [hh] at hw
  have hset : lift Z L Δ M (proj Z L Δ M Q) ⁻¹' {Q} =
      MulAction.orbit (Z ⊓ cj L (Quotient.out (proj Z L Δ M Q)) : Subgroup H)
        (QuotientGroup.mk h : H ⧸ L) := by
    rw [← fiber_eq_orbit hΔ hM, hh]
    rfl
  have hmul := Subgroup.relIndex_mul_relIndex
    ((Z ⊓ cj L (Quotient.out (proj Z L Δ M Q))) ⊓ cj L h)
    (Z ⊓ cj L (Quotient.out (proj Z L Δ M Q))) C inf_le_left
    (h1 (Quotient.out (proj Z L Δ M Q))).1
  have hA : ((Z ⊓ cj L (Quotient.out (proj Z L Δ M Q))) ⊓ cj L h).relIndex C ≠ 0 := by
    have := Subgroup.relIndex_inf_ne_zero (h1 (Quotient.out (proj Z L Δ M Q))).2 (h1 h).2
    have e : (Z ⊓ cj L (Quotient.out (proj Z L Δ M Q))) ⊓ (Z ⊓ cj L h) =
        (Z ⊓ cj L (Quotient.out (proj Z L Δ M Q))) ⊓ cj L h :=
      le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right))
    rwa [e] at this
  have hB : ((Z ⊓ cj L (Quotient.out (proj Z L Δ M Q))) ⊓ cj L h).relIndex
      (Z ⊓ cj L (Quotient.out (proj Z L Δ M Q))) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hA hmul.symm
  have hcard := ncard_orbit L (Z ⊓ cj L (Quotient.out (proj Z L Δ M Q))) h
  refine ⟨?_, ?_⟩
  · rw [hset]
    exact Set.finite_of_ncard_ne_zero (hcard ▸ hB)
  · rw [hset, Nat.card_coe_set_eq, hcard, hw]
    show ((Z ⊓ cj L _) ⊓ cj L h).relIndex C = _
    rw [← hmul, mul_comm]
end GlobalTheory.CompanionTheory.OrbitCount
