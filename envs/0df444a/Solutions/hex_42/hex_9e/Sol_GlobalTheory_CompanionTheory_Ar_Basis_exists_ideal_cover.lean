-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Basis.exists_ideal_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:04.153397+00:00
-- url     : https://prove2.me/submissions/fe8122ae-110c-486a-a620-37a021ae79ea

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule
import Theorems.hex_f4.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Basis_projective_of_torsionFree
import Theorems.hex_74.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_Basis_finrank_ideal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis
namespace GlobalTheory.CompanionTheory.Ar.Basis
theorem _root_.solution {R : Type} [CommRing R] [IsDedekindDomain R] (g : ℕ) :
    ∀ (B : Type) [AddCommGroup B] [Module R B] [Module.Finite R B] [Module.IsTorsionFree R B],
      Module.finrank R B = g →
      ∃ (ι : Type) (_ : Fintype ι) (I : ι → Ideal R) (b : ∀ i, I i →ₗ[R] B),
        Fintype.card ι = g ∧ (∀ i, I i ≠ ⊥) ∧ ⨆ i, LinearMap.range (b i) = ⊤ := by
  induction g with
  | zero =>
    intro B _ _ _ _ hB
    have hs : Subsingleton B := by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨a, ha, hax⟩ := Module.finrank_eq_zero_iff.1 hB x
      exact (smul_eq_zero.1 hax).resolve_left ha
    refine ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, by simp, fun i => i.elim, ?_⟩
    exact Subsingleton.elim _ _
  | succ g ih =>
    intro B _ _ _ _ hB
    haveI : Module.Projective R B := projective_of_torsionFree
    haveI : Nontrivial B := by
      by_contra hn
      rw [not_nontrivial_iff_subsingleton] at hn
      rw [Module.finrank_zero_of_subsingleton] at hB
      omega
    obtain ⟨x, hx⟩ := exists_ne (0 : B)
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero R hx
    let J : Ideal R := LinearMap.range f
    have hJ : J ≠ ⊥ := fun h => hf (by
      have : f x ∈ J := ⟨x, rfl⟩
      rw [h] at this
      simpa using this)
    haveI : Module.Projective R J := projective_of_torsionFree
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
      (LinearMap.range_rangeRestrict f)
    have hrank : Module.finrank R (LinearMap.ker f) = g := by
      have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
      rw [f.quotKerEquivRange.finrank_eq, hB] at h1
      have h2 : Module.finrank R (LinearMap.range f) = 1 := finrank_ideal J hJ
      omega
    obtain ⟨ι, _, I, b, hc, hI, hsup⟩ := ih (LinearMap.ker f) hrank
    let I' : Option ι → Ideal R := fun o => o.elim J I
    let b' : ∀ o, I' o →ₗ[R] B := fun o => match o with
      | none => s
      | some i => (LinearMap.ker f).subtype ∘ₗ b i
    refine ⟨Option ι, inferInstance, I', b', by simp [hc], ?_, ?_⟩
    · rintro (_ | i)
      · exact hJ
      · exact hI i
    · set T : Submodule R B := ⨆ o, LinearMap.range (b' o) with hT
      have hker : (⨆ i, LinearMap.range (b i)) ≤ T.comap (LinearMap.ker f).subtype := by
        refine iSup_le fun i => ?_
        rintro _ ⟨a, rfl⟩
        exact Submodule.mem_iSup_of_mem (some i) ⟨a, rfl⟩
      rw [hsup] at hker
      rw [eq_top_iff]
      intro z _
      have hz : f (z - s (f.rangeRestrict z)) = 0 := by
        have h3 : f.rangeRestrict (s (f.rangeRestrict z)) = f.rangeRestrict z :=
          LinearMap.congr_fun hs _
        have h4 : f (s (f.rangeRestrict z)) = f z := congrArg Subtype.val h3
        rw [map_sub, h4, sub_self]
      have h5 : z - s (f.rangeRestrict z) ∈ T :=
        hker (Submodule.mem_top (x := (⟨_, hz⟩ : LinearMap.ker f)))
      have h6 : s (f.rangeRestrict z) ∈ T :=
        Submodule.mem_iSup_of_mem none ⟨f.rangeRestrict z, rfl⟩
      simpa using T.add_mem h5 h6
end GlobalTheory.CompanionTheory.Ar.Basis
