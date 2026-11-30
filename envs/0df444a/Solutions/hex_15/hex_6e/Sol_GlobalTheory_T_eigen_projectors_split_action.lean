-- Prove2me | solution 1 for GlobalTheory.T.eigen_projectors_split_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:53:07.458182+00:00
-- url     : https://prove2.me/submissions/90eb48e5-04cb-4db8-b69f-21355d872489

import Mathlib
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitActionStatement
import Theorems.hex_5e.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SplitProj_split_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (L : C.I → AddSubgroup V) (O k S : Type) [CommRing O] [Field k] [Algebra k K] [Fintype S] [DecidableEq S] (χ : S → (O →+* k)), IsSplit χ → (∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) → ∀ ρ : O →+* Module.End K V, IsBun C L → (∀ a, IsHom C L L (ρ a)) → ∃ e : S → Module.End K V, (∀ s, IsHom C L L (e s)) ∧ (∀ s x, e s x ∈ (eig (fun a => ρ a) (fun a => algebraMap k K (χ s a)))) ∧ (∀ s, ∀ x ∈ (eig (fun a => ρ a) (fun a => algebraMap k K (χ s a))), e s x = x) ∧ (∀ x, ∑ s, e s x = x) ∧ ∀ s, ∃ (m : ℕ) (c : Fin m → k) (a : Fin m → O), (∀ t, ∑ j, c j * χ t (a j) = if t = s then 1 else 0) ∧ e s = ∑ j, algebraMap k K (c j) • ρ (a j) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.SplitProj.split_proj | exact GlobalTheory.CompanionTheory.Ar.Crv.SplitProj.split_proj | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.SplitProj.split_proj <;> assumption)
end _root_.GlobalTheory.T
