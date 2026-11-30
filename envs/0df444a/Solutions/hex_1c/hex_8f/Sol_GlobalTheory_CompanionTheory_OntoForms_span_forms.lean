-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.span_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:47:43.176355+00:00
-- url     : https://prove2.me/submissions/e28d909a-e290-4a48-bc93-d1ac4f1b1fc8

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws
import Theorems.hex_8d.hex_23.Thm_GlobalTheory_CompanionTheory_OntoForms_mem_of_span
import Theorems.hex_04.hex_b3.Thm_GlobalTheory_CompanionTheory_OntoForms_smul_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {a : ℕ}
variable (K A a)
namespace GlobalTheory.CompanionTheory.OntoForms
theorem _root_.solution : Submodule.span K {ω : Om K A a | ∃ g₀ g, ω = form K g₀ g} = ⊤ := by
  classical
  set S := Submodule.span K {ω : Om K A a | ∃ g₀ g, ω = form K g₀ g} with hS
  have hsm : ∀ (c : A) x, x ∈ S → c • x ∈ S := by
    intro c x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨g₀, g, rfl⟩ := h
      exact Submodule.subset_span ⟨c * g₀, g, smul_form c g₀ g⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact S.add_mem hx hy
    | smul k x _ hx => rw [smul_comm]; exact S.smul_mem k hx
  let S' : Submodule A (Om K A a) :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      smul_mem' := hsm }
  have hι : ∀ v, ιMulti A a v ∈ S' := fun v =>
    mem_of_span (ιMulti A a (M := Ω[A⁄K])).toMultilinearMap S'
      (fun _ => Set.range (KaehlerDifferential.D K A)) Finset.univ
      (fun _ _ => KaehlerDifferential.span_range_derivation K A)
      (fun v hv => by
        choose g hg using hv
        have hv' : v = fun k => KaehlerDifferential.D K A (g k) := funext fun k => (hg k).symm
        subst hv'
        exact Submodule.subset_span ⟨1, g, by simp [form]⟩)
      v (by simp)
  have hle : Submodule.span A (Set.range (ιMulti A a (M := Ω[A⁄K]))) ≤ S' := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact hι v
  rw [ιMulti_span] at hle
  rw [eq_top_iff]
  intro ω _
  exact hle (Submodule.mem_top (x := ω))
end GlobalTheory.CompanionTheory.OntoForms
