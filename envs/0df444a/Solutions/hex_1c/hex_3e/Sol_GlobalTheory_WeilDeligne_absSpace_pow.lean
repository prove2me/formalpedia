-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.absSpace_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:49:09.562128+00:00
-- url     : https://prove2.me/submissions/a28e8f1f-b021-4044-9d29-2f0b625ecba9

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_21.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowEqPowOfWeilDegreeEqSmoothStatement
import Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenspaceLeEigenspacePow
import Theorems.hex_f1.hex_d5.Thm_GlobalTheory_WeilDeligne_eigenspace_le_eigenspace_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.WeilDeligne
namespace GlobalTheory.WeilDeligne
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {f : End ℂ V} (hf : f.IsSemisimple) {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) :
    absSpace (f ^ m) (r ^ m) = absSpace f r := by
  have hP : absSpace f r ≤ absSpace (f ^ m) (r ^ m) :=
    iSup₂_le fun α hα => (eigenspace_le_eigenspace_pow f α m).trans
      (le_iSup₂_of_le (f := fun (β : ℂ) (_ : ‖β‖ = r ^ m) => (f ^ m).eigenspace β) (α ^ m)
        (by rw [norm_pow, hα]) le_rfl)
  set Q : Submodule ℂ V := ⨆ β ∈ {β : ℂ | ‖β‖ ≠ r ^ m}, (f ^ m).eigenspace β with hQ
  have hd : Disjoint (absSpace (f ^ m) (r ^ m)) Q :=
    (End.eigenspaces_iSupIndep (f ^ m)).disjoint_biSup_biSup
      (s := {β : ℂ | ‖β‖ = r ^ m}) (t := {β : ℂ | ‖β‖ ≠ r ^ m})
      (Set.disjoint_left.mpr fun _ h1 h2 => h2 h1)
  have ht : absSpace f r ⊔ Q = ⊤ := by
    rw [eq_top_iff, ← hf.iSup_eigenspace_eq_top]
    refine iSup_le fun α => ?_
    by_cases hα : ‖α‖ = r
    · exact le_sup_of_le_left
        (le_iSup₂_of_le (f := fun (β : ℂ) (_ : ‖β‖ = r) => f.eigenspace β) α hα le_rfl)
    · refine le_sup_of_le_right ((eigenspace_le_eigenspace_pow f α m).trans ?_)
      refine le_iSup₂_of_le (f := fun β (_ : β ∈ {β : ℂ | ‖β‖ ≠ r ^ m}) => (f ^ m).eigenspace β)
        (α ^ m) ?_ le_rfl
      intro h
      rw [norm_pow] at h
      exact hα ((pow_left_inj₀ (norm_nonneg α) hr hm.ne').mp h)
  calc absSpace (f ^ m) (r ^ m) = (absSpace f r ⊔ Q) ⊓ absSpace (f ^ m) (r ^ m) := by
        rw [ht, top_inf_eq]
    _ = absSpace f r := by rw [sup_inf_assoc_of_le _ hP, hd.symm.eq_bot, sup_bot_eq]
end GlobalTheory.WeilDeligne
