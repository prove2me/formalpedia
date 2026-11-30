-- Prove2me | solution 1 for PositivityTheory.HtPt.Ch.split_ses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:10:58.994618+00:00
-- url     : https://prove2.me/submissions/a6cf6a86-5fa5-414f-a0c3-4dab4880e459

import Mathlib
import Definitions.hex_c8.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitActionStatement
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DegLeOfEquiv
import Definitions.hex_1b.hex_b3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChSplit
import Theorems.hex_e4.hex_ca.Thm_PositivityTheory_HtPt_Ch_mem_eig
import Theorems.hex_b2.hex_be.Thm_PositivityTheory_HtPt_Ch_comb_eig
import Theorems.hex_5e.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SplitProj_split_proj
import Theorems.hex_2f.hex_24.Thm_PositivityTheory_HtPt_Ch_ses_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ch
namespace PositivityTheory.HtPt.Ch
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (V' : Type) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V'] (V'' : Type) [AddCommGroup V''] [Module K V''] [FiniteDimensional K V''] (L : C.I → AddSubgroup V) (L' : C.I → AddSubgroup V') (L'' : C.I → AddSubgroup V'') (f : V →ₗ[K] V') (g : V' →ₗ[K] V'') (O k S : Type) [CommRing O] [Field k] [Algebra k K] [Fintype S] [DecidableEq S] (χ : S → (O →+* k)), IsSplit χ → (∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) → ∀ (ρ : O → V →ₗ[K] V) (ρ' : O →+* Module.End K V') (ρ'' : O → V'' →ₗ[K] V''), IsBun C L' → (∀ a, IsHom C L' L' (ρ' a)) → ShortExact C L L' L'' f g → (∀ a x, f (ρ a x) = ρ' a (f x)) → (∀ a y, g (ρ' a y) = ρ'' a (g y)) → ∀ s, subDeg C L' (eig (fun a => ρ' a) (fun a => algebraMap k K (χ s a))) = subDeg C L (eig (fun a => ρ a) (fun a => algebraMap k K (χ s a))) + subDeg C L'' (eig (fun a => ρ'' a) (fun a => algebraMap k K (χ s a))) := by
  intro K _ C V _ _ _ V' _ _ _ V'' _ _ _ L L' L'' f g O k S _ _ _ _ _ χ hχ hv ρ ρ' ρ'' hL' hρ' hS hf hg s
  obtain ⟨e, he_hom, he_mem, -, -, he_comb⟩ :=
    SplitProj.split_proj K C V' L' O k S χ hχ hv ρ' hL' hρ'
  obtain ⟨m, c, a, hc, hes⟩ := he_comb s
  have key : ∀ y, g y ∈ eig ρ'' (fun a => algebraMap k K (χ s a)) → g (e s y) = g y := by
    intro y hy
    have h1 := comb_eig ρ'' (fun a => χ s a) hy c a
    rw [hes, LinearMap.sum_apply, map_sum]
    simp only [LinearMap.smul_apply, map_smul, hg]
    rw [h1, hc s, if_pos rfl, map_one, one_smul]
  have hA : ∀ x, x ∈ eig ρ (fun a => algebraMap k K (χ s a)) ↔
      f x ∈ eig (fun a => ρ' a) (fun a => algebraMap k K (χ s a)) := by
    intro x
    rw [mem_eig, mem_eig]
    constructor
    · intro h b
      rw [← hf, h b, map_smul]
    · intro h b
      apply hS.1
      rw [hf, h b, map_smul]
  have hB : ∀ z, z ∈ eig ρ'' (fun a => algebraMap k K (χ s a)) ↔
      ∃ y ∈ eig (fun a => ρ' a) (fun a => algebraMap k K (χ s a)), g y = z := by
    intro z
    constructor
    · intro hz
      obtain ⟨y, rfl⟩ := hS.2.2.1 z
      exact ⟨e s y, he_mem s y, key y hz⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mem_eig] at hy ⊢
      intro b
      rw [← hg, hy b, map_smul]
  obtain ⟨I, -, hdeg, hImem⟩ := ses_restrict hL' hS _ _ _ hA hB
  have hIeq : I = sub C L'' (eig ρ'' (fun a => algebraMap k K (χ s a))) := by
    funext i
    ext z
    rw [hImem]
    change _ ↔ (z : V'') ∈ L'' i
    constructor
    · rintro ⟨y, hy, -, hyz⟩
      exact (hS.2.2.2.2 i _).2 ⟨y, hy, hyz⟩
    · intro hz
      obtain ⟨y, hy, hyz⟩ := (hS.2.2.2.2 i _).1 hz
      refine ⟨e s y, he_hom s i y hy, he_mem s y, ?_⟩
      rw [key y (hyz ▸ z.2)]
      exact hyz
  rw [hdeg, hIeq]
  rfl
end PositivityTheory.HtPt.Ch
