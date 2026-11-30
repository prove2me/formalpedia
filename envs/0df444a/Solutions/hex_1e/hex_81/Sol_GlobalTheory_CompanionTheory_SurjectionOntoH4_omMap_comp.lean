-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:04.962881+00:00
-- url     : https://prove2.me/submissions/0e66af11-2446-417c-a075-f8408dc6a663

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Theorems.hex_ba.hex_94.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_map_map_apply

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable {K : Type} [CommRing K] {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution (φ : A →ₐ[K] B) (χ : B →ₐ[K] C) (a : ℕ) (ω : Om K A a) :
    omMap χ a (omMap φ a ω) = omMap (χ.comp φ) a ω := by
  have hs : ω ∈ (⊤ : Submodule A (Om K A a)) := trivial
  rw [← exteriorPower.ιMulti_span] at hs
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [omMap_ιMulti, omMap_ιMulti, omMap_ιMulti]
    congr 1
    funext k
    exact map_map_apply φ χ (v k)
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => rw [omMap_smul, omMap_smul, omMap_smul, hx]; rfl
end GlobalTheory.CompanionTheory.SurjectionOntoH4
