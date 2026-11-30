-- Prove2me | solution 1 for GlobalTheory.HerbCore.span_range_compMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:21:27.053376+00:00
-- url     : https://prove2.me/submissions/663ec091-9d86-44a4-a561-8c4623bcf8f9

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactor
import Theorems.hex_9f.hex_7c.Thm_GlobalTheory_HerbCore_cofac_mul_cofac
import Theorems.hex_11.hex_28.Thm_GlobalTheory_HerbCore_ev_cofac_of_ne
import Theorems.hex_25.hex_ce.Thm_GlobalTheory_HerbCore_ev_cofac_self_ne_zero
import Theorems.hex_fa.hex_b8.Thm_GlobalTheory_HerbCore_mem_filKer_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HerbCore
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S] [DecidableEq S]
  {a : S → Int0 v} {N : ℕ} {Fil : Submodule (RS a) (Fin N → RS a)}
namespace GlobalTheory.HerbCore
theorem _root_.solution (ha : Function.Injective a) (τ : S) :
    Submodule.span C (Set.range (compMap v a Fil τ)) = ⊤ := by
  set W := Submodule.span C (Set.range (compMap v a Fil τ)) with hW
  have key : ∀ (s : {s // s ≠ τ}) (y : Fin N → Int0 v) (hy : y ∈ eigQuot a Fil s.1)
      (hy' : (fun i => (y i : C)) ∈ compSpan v a Fil s.1),
      Pi.single (M := fun t : {t // t ≠ τ} => compSpan v a Fil t.1) s ⟨fun i => (y i : C), hy'⟩ ∈ W := by
    intro s y hy hy'
    obtain ⟨x0, hx0, rfl⟩ := hy
    have hz : cofac a s.1 • x0 ∈ filKer a Fil τ := by
      rw [mem_filKer_iff]
      refine ⟨Fil.smul_mem _ hx0, ?_⟩
      rw [smul_smul, cofac_mul_cofac s.2, zero_smul]
    have hd : ((ev a s.1 (cofac a s.1) : Int0 v) : C) ≠ 0 := by
      rw [Ne, ZeroMemClass.coe_eq_zero]; exact ev_cofac_self_ne_zero ha s.1
    have hval : compMap v a Fil τ ⟨cofac a s.1 • x0, hz⟩ =
        ((ev a s.1 (cofac a s.1) : Int0 v) : C) •
          Pi.single (M := fun t : {t // t ≠ τ} => compSpan v a Fil t.1) s
            ⟨fun i => ((comp a N s.1 x0) i : C), hy'⟩ := by
      funext t; apply Subtype.ext; funext i
      by_cases h : t = s
      · subst h; simp [compMap]; exact Or.inl rfl
      · have h' : t.1 ≠ s.1 := fun e => h (Subtype.ext e)
        simp [compMap, Pi.single_eq_of_ne h, ev_cofac_of_ne h']
    have : Pi.single (M := fun t : {t // t ≠ τ} => compSpan v a Fil t.1) s
        ⟨fun i => ((comp a N s.1 x0) i : C), hy'⟩ =
        (((ev a s.1 (cofac a s.1) : Int0 v) : C))⁻¹ • compMap v a Fil τ ⟨cofac a s.1 • x0, hz⟩ := by
      rw [hval, smul_smul, inv_mul_cancel₀ hd, one_smul]
    rw [this]
    exact W.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  have hsingle : ∀ (s : {s // s ≠ τ}) (w : compSpan v a Fil s.1),
      Pi.single (M := fun t : {t // t ≠ τ} => compSpan v a Fil t.1) s w ∈ W := by
    intro s w
    obtain ⟨w, hw⟩ := w
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact key s y hy _
    | zero =>
      have : (⟨0, Submodule.zero_mem _⟩ : compSpan v a Fil s.1) = 0 := rfl
      rw [this, Pi.single_zero]; exact W.zero_mem
    | add x z hx hz ihx ihz =>
      have : (⟨x + z, Submodule.add_mem _ hx hz⟩ : compSpan v a Fil s.1) = ⟨x, hx⟩ + ⟨z, hz⟩ := rfl
      rw [this, Pi.single_add]; exact W.add_mem ihx ihz
    | smul c x hx ih =>
      have : (⟨c • x, Submodule.smul_mem _ c hx⟩ : compSpan v a Fil s.1) = c • ⟨x, hx⟩ := rfl
      rw [this, Pi.single_smul]; exact W.smul_mem c ih
  rw [eq_top_iff]
  intro p _
  rw [← Finset.univ_sum_single p]
  exact W.sum_mem fun s _ => hsingle s (p s)
end GlobalTheory.HerbCore
