-- Prove2me | solution 1 for GlobalTheory.Doubling.ioH_mem_ratPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:54:17.007574+00:00
-- url     : https://prove2.me/submissions/2b5c0491-78f2-42d9-890e-448f686f5b57

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_1f.hex_89.Thm_GlobalTheory_Doubling_ioH_diagH
import Theorems.hex_26.hex_36.Thm_GlobalTheory_AdelicU_range_ratEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable (h : Q = dblGram finSumFinEquiv J)
omit [NumberField E]
namespace GlobalTheory.Doubling
theorem _root_.solution {g g' : GAd σ J} (hg : g ∈ AdelicU.ratPts σ J) (hg' : g' ∈ AdelicU.ratPts σ J) :
    ioH _ σ h (g, g') ∈ AdelicU.ratPts σ Q := by
  rw [← range_ratEmb σ J] at hg hg'
  rw [← range_ratEmb σ Q]
  obtain ⟨γ, rfl⟩ := hg
  obtain ⟨γ', rfl⟩ := hg'
  exact ⟨ioU (σ : E →+* E) finSumFinEquiv h (γ, γ'), (ioH_diagH h γ γ').symm⟩
end GlobalTheory.Doubling
