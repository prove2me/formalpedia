-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_multi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:02:27.142451+00:00
-- url     : https://prove2.me/submissions/06b8a186-6b97-494f-8c70-65e5aacd61ba

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
import Theorems.hex_5f.hex_56.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_span_multi
import Theorems.hex_e7.hex_4b.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_form_update_add
import Theorems.hex_70.hex_56.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_form_update_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution {N : Type} [AddCommMonoid N] [Module K N] {a : ℕ} (Φ : Om K A a →ₗ[K] N) (T : Submodule K N)
    (y₀ : A) (V : Fin a → Set A) (h : ∀ x : Fin a → A, (∀ i, x i ∈ V i) → Φ (form K y₀ x) ∈ T)
    (y : Fin a → A) (hy : ∀ i, y i ∈ Submodule.span K (V i)) : Φ (form K y₀ y) ∈ T :=
  span_multi (fun x => Φ (form K y₀ x)) T
    (fun x i u v => by
      show Φ _ = Φ _ + Φ _
      rw [form_update_add, map_add])
    (fun x i c u => by
      show Φ _ = c • Φ _
      rw [form_update_smul, map_smul])
    V h y hy
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
