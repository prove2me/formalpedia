-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.lift_highest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:32:07.648535+00:00
-- url     : https://prove2.me/submissions/25e4d5ce-2bd4-4c4f-8639-86c171a182c7

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_49.hex_b8.Thm_GlobalTheory_CompanionTheory_KTypeCone_orth_stable
import Theorems.hex_47.hex_c3.Thm_GlobalTheory_CompanionTheory_KTypeCone_eq_zero_of_mem_orth
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {Y X : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution [AddCommGroup X] [Module ℂ X] {Kf : Fin n → Fin n → Module.End ℂ Y}
    (hK : ∀ a b (x y : Y), ⟪Kf a b x, y⟫_ℂ = ⟪x, Kf b a y⟫_ℂ) {S : Submodule ℂ Y} [FiniteDimensional ℂ S]
    (hS : ∀ a b, ∀ w ∈ S, Kf a b w ∈ S) (π : Y →ₗ[ℂ] X) (KX : Fin n → Fin n → Module.End ℂ X)
    (hπ : ∀ a b y, π (Kf a b y) = KX a b (π y)) {ν : Fin n → ℝ} {m : Y} (hm : m ∈ S)
    (hx : KHighest (fun _ => true) KX ν (π m)) :
    ∃ y ∈ S, π y = π m ∧ KHighest (fun _ => true) Kf ν y := by
  let T : Submodule ℂ Y := S ⊓ LinearMap.ker π
  haveI : FiniteDimensional ℂ T := Submodule.finiteDimensional_inf_left S _
  haveI : CompleteSpace T := FiniteDimensional.complete ℂ T
  have hT : ∀ a b, ∀ w ∈ T, Kf a b w ∈ T := fun a b w hw =>
    ⟨hS a b w hw.1, by
      have h0 : π w = 0 := hw.2
      show π (Kf a b w) = 0
      rw [hπ, h0, map_zero]⟩
  obtain ⟨t, ht, c, hc, e⟩ := T.exists_add_mem_mem_orthogonal m
  have hcS : c ∈ S := by
    have : c = m - t := by rw [e]; abel
    rw [this]
    exact S.sub_mem hm ht.1
  have hπt : π t = 0 := ht.2
  have hπc : π c = π m := by rw [e, map_add, hπt, zero_add]
  refine ⟨c, hcS, hπc, fun a => ?_, fun a b hab he => ?_⟩
  · have h1 : Kf a a c - (ν a : ℂ) • c ∈ T := by
      refine ⟨S.sub_mem (hS a a c hcS) (S.smul_mem _ hcS), ?_⟩
      show π (Kf a a c - (ν a : ℂ) • c) = 0
      rw [map_sub, map_smul, hπ, hπc, hx.1 a, sub_self]
    have h2 : Kf a a c - (ν a : ℂ) • c ∈ Tᗮ := Tᗮ.sub_mem (orth_stable hK hT a a hc) (Tᗮ.smul_mem _ hc)
    exact sub_eq_zero.1 (eq_zero_of_mem_orth h1 h2)
  · have h1 : Kf a b c ∈ T := by
      refine ⟨hS a b c hcS, ?_⟩
      show π (Kf a b c) = 0
      rw [hπ, hπc, hx.2 a b hab he]
    exact eq_zero_of_mem_orth h1 (orth_stable hK hT a b hc)
end GlobalTheory.CompanionTheory.KTypeCone
