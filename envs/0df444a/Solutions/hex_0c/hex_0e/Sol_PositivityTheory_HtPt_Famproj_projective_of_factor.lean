-- Prove2me | solution 1 for PositivityTheory.HtPt.Famproj.projective_of_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:40:51.136872+00:00
-- url     : https://prove2.me/submissions/ee6906f7-6d10-4228-99ef-dfb692f8a939

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (h : ∀ m : Ideal A, m.IsMaximal → ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Projective A N)
      (f : M →ₗ[A] N) (g : N →ₗ[A] M) (t : A), t ∉ m ∧ ∀ x, g (f x) = t • x) : Module.Projective A M := by
  classical
  choose N inst1 inst2 proj f g t ht hfg using fun m : {m : Ideal A // m.IsMaximal} => h m.1 m.2
  have hspan : (1 : A) ∈ Submodule.span A (Set.range t) := by
    by_contra h1
    have hne : Ideal.span (Set.range t) ≠ ⊤ := fun h2 => h1 (by
      change (1 : A) ∈ Ideal.span (Set.range t)
      rw [h2]
      trivial)
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact ht ⟨m, hm⟩ (hle (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine Module.Projective.of_split (M := DirectSum _ N)
    (∑ i ∈ c.support, (DirectSum.lof A _ N i).comp (f i))
    (DirectSum.toModule A _ M (fun i => c i • g i)) ?_
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    DirectSum.toModule_lof, LinearMap.smul_apply, hfg, LinearMap.id_apply, smul_smul]
  rw [← Finset.sum_smul]
  rw [Finsupp.sum] at hc
  simp only [smul_eq_mul] at hc
  rw [hc, one_smul]
end PositivityTheory.HtPt.Famproj
