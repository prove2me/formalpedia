-- Prove2me | solution 1 for SheetDecomposition.Fib.isGenU_reU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:43:01.050688+00:00
-- url     : https://prove2.me/submissions/c633128e-c4cd-4c22-9f8a-d84941034150

import Definitions.hex_a2.hex_35.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibA
import Definitions.hex_18.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PIntNumSymm
import Definitions.hex_9e.hex_20.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFib
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_16.hex_1b.Thm_SheetDecomposition_ValEq_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open SheetDecomposition.Fib
variable {Ψ : Type} {p q : ℕ} {K : Type}
variable {Ψ' : Type} {Ω : Type}
namespace SheetDecomposition.Fib
theorem _root_.solution {k : Type} [Field k] [Field Ω] [Algebra k Ω] (ε : Ψ' ≃ Ψ)
    (u : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (rk Ψ p q s)) Ω) {d : ℕ} (h : IsGenU k u d) : IsGenU k (reU ε u) d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, h4, ?_⟩
  · rintro (τ | τ) m
    · exact h1 (Sum.inl (ε τ)) m
    · exact h1 (Sum.inr (ε τ)) m
  · rintro (τ | τ) l m hlm
    · exact h2 (Sum.inl (ε τ)) l m hlm
    · exact h2 (Sum.inr (ε τ)) l m hlm
  · have e : (fun q : Ent (rk Ψ' p q) => reU ε u q.1 q.2.1.1 q.2.1.2) =
        (fun q : Ent (rk Ψ p q) => u q.1 q.2.1.1 q.2.1.2) ∘ reEnt ε := by
      funext ⟨s, x⟩
      rcases s with τ | τ <;> rfl
    rw [e]
    refine h3.comp _ ?_
    rintro ⟨s, x⟩ ⟨s', x'⟩ he
    rcases s with τ | τ <;> rcases s' with τ' | τ'
    · obtain ⟨hs, hx⟩ := Sigma.mk.inj_iff.1 he
      have ht : τ = τ' := ε.injective (Sum.inl.inj hs)
      subst ht
      have hx' : x = x' := eq_of_heq hx
      subst hx'
      rfl
    · obtain ⟨hs, _⟩ := Sigma.mk.inj_iff.1 he
      exact absurd hs Sum.inl_ne_inr
    · obtain ⟨hs, _⟩ := Sigma.mk.inj_iff.1 he
      exact absurd hs Sum.inr_ne_inl
    · obtain ⟨hs, hx⟩ := Sigma.mk.inj_iff.1 he
      have ht : τ = τ' := ε.injective (Sum.inr.inj hs)
      subst ht
      have hx' : x = x' := eq_of_heq hx
      subst hx'
      rfl
  · have e : (Set.range fun q : (s : Ψ' ⊕ Ψ') × Fin (rk Ψ' p q s) × Fin (rk Ψ' p q s) => reU ε u q.1 q.2.1 q.2.2) =
        Set.range fun q : (s : Ψ ⊕ Ψ) × Fin (rk Ψ p q s) × Fin (rk Ψ p q s) => u q.1 q.2.1 q.2.2 := by
      ext z
      constructor
      · rintro ⟨⟨s, l, m⟩, rfl⟩
        rcases s with τ | τ
        · exact ⟨⟨Sum.inl (ε τ), l, m⟩, rfl⟩
        · exact ⟨⟨Sum.inr (ε τ), l, m⟩, rfl⟩
      · rintro ⟨⟨s, l, m⟩, rfl⟩
        rcases s with τ | τ
        · exact ⟨⟨Sum.inl (ε.symm τ), l, m⟩, congrArg (fun X => u (Sum.inl X) l m) (ε.apply_symm_apply τ)⟩
        · exact ⟨⟨Sum.inr (ε.symm τ), l, m⟩, congrArg (fun X => u (Sum.inr X) l m) (ε.apply_symm_apply τ)⟩
    rw [e]
    exact h5
end SheetDecomposition.Fib
