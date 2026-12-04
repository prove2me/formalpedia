-- Prove2me | solution 1 for GlobalTheory.HeightCounting.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:59:25.650002+00:00
-- url     : https://prove2.me/submissions/c3cbe55e-a944-43a1-9081-69064341e45e

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_71.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxUnramifiedSubfieldConjIff
import Theorems.hex_7d.hex_43.Thm_GlobalTheory_PlaceBridge_algEquiv_ext
import Theorems.hex_56.hex_ab.Thm_GlobalTheory_PlaceBridge_denseRange_embedding
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_PlaceBridge_exists_algEquiv
import Theorems.hex_bd.hex_ab.Thm_GlobalTheory_PlaceBridge_norm_eq_of_le_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.HeightCounting
variable {l : ℕ} [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {O₁ O₂ : Type} [CommRing O₁] [Algebra ℤ_[l] O₁] [TopologicalSpace O₁]
  [CommRing O₂] [Algebra ℤ_[l] O₂] [TopologicalSpace O₂]
  (B₁ : LocBridge l E Ω (Dec (F := E) A) O₁) (B₂ : LocBridge l E Ω (Dec (F := E) A) O₂)
omit [NumberField E]
namespace GlobalTheory.HeightCounting
theorem _root_.solution (h₁ : GlobalTheory.Pst.Induces B₁) (h₂ : GlobalTheory.Pst.Induces B₂) :
    ∃ g : GQ l, (∀ x, g (B₁.j x) = B₂.j x) ∧ (∀ x, x ∈ B₁.Kw.1 ↔ g x ∈ B₂.Kw.1) ∧
      ∀ (σ₁ : ↥(GK B₁.Kw)) (σ₂ : ↥(GK B₂.Kw)), (σ₂ : GQ l) * g = g * σ₁ → B₁.e.symm σ₁ = B₂.e.symm σ₂ := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  have hd := PlaceBridge.denseRange_embedding B₁.j
  obtain ⟨g, hg⟩ := PlaceBridge.exists_algEquiv B₁.j B₂.j hd
    (PlaceBridge.norm_eq_of_le_one_iff _ _ fun x => (h₁ x).symm.trans (h₂ x))
  have he : ∀ σ, (B₂.e σ : GQ l) * g = g * B₁.e σ := fun σ =>
    PlaceBridge.algEquiv_ext hd fun x => by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg, B₁.e_comm, B₂.e_comm, hg]
  have hm : ∀ (K : FinExt l) (x : Om l), x ∈ K.1 ↔ ∀ σ : ↥(GK K), (σ : GQ l) x = x := fun K x => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K.1, IntermediateField.mem_fixedField_iff]
    exact ⟨fun h σ => h σ σ.2, fun h σ hσ => h ⟨σ, hσ⟩⟩
  refine ⟨g, hg, fun x => ?_, fun σ₁ σ₂ e => ?_⟩
  · rw [hm, hm, B₁.e.surjective.forall, B₂.e.surjective.forall]
    refine forall_congr' fun σ => ?_
    rw [← AlgEquiv.mul_apply, he, AlgEquiv.mul_apply, g.injective.eq_iff]
  · obtain ⟨σ, rfl⟩ := B₁.e.surjective σ₁
    rw [← he, mul_left_inj] at e
    rw [Subtype.ext e, B₁.e.symm_apply_apply, B₂.e.symm_apply_apply]
end GlobalTheory.HeightCounting
