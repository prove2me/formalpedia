-- Prove2me | solution 1 for PositivityTheory.Xgn.A_xgr_r_om.sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:40:30.366812+00:00
-- url     : https://prove2.me/submissions/7cf612e9-e603-4679-8a3e-9c8f39ba6a26

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d9.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusChainCarry
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_cc.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderFundamentalCharacter
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterIdealPrincipalEigen
import Definitions.hex_f3.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalCharacterIdealPowers
import Definitions.hex_1f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FundamentalIdealFrobeniusPowersStatement
import Definitions.hex_d1.hex_4d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XXgrROm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_xgr_r_om
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
  {F : Type} [Field F]
namespace PositivityTheory.Xgn.A_xgr_r_om
theorem _root_.solution (hv : v.Integers R) {X : Type} (s : Set (X → C)) (l : (X → C) →ₗ[R] C)
    (b : NNReal) (h : ∀ g ∈ s, ∀ g' ∈ s, v (l (g * g')) ≤ b) :
    ∀ g ∈ sqIdeal (Submodule.span R s), v (l g) ≤ b := by
  have key : ∀ x y : X → C, v (l x) ≤ b → v (l y) ≤ b → v (l (x + y)) ≤ b := by
    intro x y hx hy
    rw [map_add]
    exact le_trans (v.map_add _ _) (max_le hx hy)
  have ksm : ∀ (r : R) (x : X → C), v (l x) ≤ b → v (l (r • x)) ≤ b := by
    intro r x hx
    rw [map_smul, Algebra.smul_def, map_mul]
    exact le_trans (mul_le_of_le_one_left (by positivity) (hv.map_le_one r)) hx
  have k0 : v (l 0) ≤ b := by simp
  have step : ∀ g ∈ Submodule.span R s, ∀ g' ∈ Submodule.span R s, v (l (g * g')) ≤ b := by
    intro g hg g' hg'
    induction hg using Submodule.span_induction with
    | mem x hx =>
      induction hg' using Submodule.span_induction with
      | mem y hy => exact h x hx y hy
      | zero => simpa using k0
      | add y z _ _ hy hz => rw [mul_add]; exact key _ _ hy hz
      | smul r y _ hy => rw [mul_smul_comm]; exact ksm r _ hy
    | zero => simpa using k0
    | add x z _ _ hx hz => rw [add_mul]; exact key _ _ hx hz
    | smul r x _ hx => rw [smul_mul_assoc]; exact ksm r _ hx
  intro g hg
  unfold sqIdeal at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, f', hf', rfl⟩ := hx
    exact step f hf f' hf'
  | zero => exact k0
  | add x z _ _ hx hz => exact key _ _ hx hz
  | smul r x _ hx => exact ksm r _ hx
end PositivityTheory.Xgn.A_xgr_r_om
