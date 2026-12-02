-- Prove2me | solution 1 for LateralTheory.E.KillCokPf.Asm.Assemble_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T16:04:31.354815+00:00
-- url     : https://prove2.me/submissions/6e2a75ee-c408-4e50-8200-a4fa7f360a20

import Definitions.hex_b0.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling
import Definitions.hex_33.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_FiniteSubcover
import Definitions.hex_28.hex_06.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_AssembleOf
import Theorems.hex_25.hex_ed.Thm_LateralTheory_E_KillCokPf_Asm_sps_pi
import Theorems.hex_6a.hex_24.Thm_LateralTheory_E_KillCokPf_Lem_finite_subcover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.KillCokPf LateralTheory.E.KillCokPf.Asm
namespace LateralTheory.E.KillCokPf.Asm
theorem _root_.solution (hG : ProdGlue) : LateralTheory.E.KillCokPf.Assemble := by
  intro hC q _ i D Y' φ' m y hloc
  have h' : ∀ x : PrimeSpectrum D, ∃ (D₁ : CommRingCat.{0}) (e : D ⟶ D₁), Et e ∧
      x ∈ Set.range (PrimeSpectrum.comap e.hom) ∧
      ∃ (Y₁ : CommRingCat.{0}) (u : Y' ⟶ Y₁) (φ₁ : D₁ ⟶ Y₁), IsPushout φ' e u φ₁ ∧
      pull _ (sch.map (Spec.map u)) (tw q i) m y ∈ Set.range (pull _ (sch.map (Spec.map φ₁)) (tw q i) m) := by
    intro x
    obtain ⟨D₁, e, Q₁, he, hQ₁, hc, rest⟩ := hloc x.asIdeal x.isPrime
    exact ⟨D₁, e, he, ⟨⟨Q₁, hQ₁⟩, PrimeSpectrum.ext hc⟩, rest⟩
  choose D₁ e he hx hY using h'
  obtain ⟨s, hs⟩ := LateralTheory.E.KillCokPf.Lem.finite_subcover D₁ e he hx
  obtain ⟨het, Y'', u, φ'', hpo, hy⟩ := hG hC q i φ' m y (ι := s) (fun k => D₁ k.1) (fun k => e k.1)
    (fun k => he k.1) (fun k => hY k.1)
  refine ⟨_, _, Y'', u, φ'', het, sps_pi _ _ ?_, hpo, hy⟩
  intro x
  obtain ⟨r, hr, hxr⟩ := hs x
  exact ⟨⟨r, hr⟩, hxr⟩
end LateralTheory.E.KillCokPf.Asm
