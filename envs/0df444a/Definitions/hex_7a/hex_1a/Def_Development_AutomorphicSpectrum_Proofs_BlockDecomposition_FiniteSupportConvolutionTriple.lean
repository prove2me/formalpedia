-- Prove2me | Definitions.hex_7a.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportConvolutionTriple
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportConvolutionTriple
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T21:40:52.987802+00:00
-- url     : https://prove2.me/theorems/7a1aa721-5ee0-4105-9708-4401c8464b68
-- title:
--   Finite Support Convolution Triple
-- statement:
--   Definitions and structural lemmas for Finite Support Convolution Triple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteSupportConvolutionTriple.lean

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.HeckeProduct
section Single
variable {G M V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
noncomputable def heckeSum (π : Representation ℂ G V) (K : Subgroup G) (f : G → ℂ) (u : V) : V :=
  ∑ᶠ q : G ⧸ K, f q.out • π q.out u
variable (π : Representation ℂ G V) (K : Subgroup G) {f : G → ℂ}
noncomputable def heckeLin (hf : (Function.support fun q : G ⧸ K => f q.out).Finite) : V →ₗ[ℂ] V :=
  ∑ q ∈ hf.toFinset, f q.out • π q.out
end Single
section Product
variable {G₁ G₂ V : Type} [Group G₁] [Group G₂] [AddCommGroup V] [Module ℂ V]
noncomputable def cosetPairEquiv (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) :
    (G₁ ⧸ K₁) × (G₂ ⧸ K₂) ≃ (G₁ × G₂) ⧸ K₁.prod K₂ :=
  Equiv.ofBijective (fun p => (((p.1.out, p.2.out) : G₁ × G₂) : (G₁ × G₂) ⧸ K₁.prod K₂)) (by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' := QuotientGroup.eq.1 h
      rw [Subgroup.mem_prod] at h'
      have ha : (a.out : G₁ ⧸ K₁) = a'.out := QuotientGroup.eq.2 h'.1
      have hb : (b.out : G₂ ⧸ K₂) = b'.out := QuotientGroup.eq.2 h'.2
      simp only [QuotientGroup.out_eq'] at ha hb
      rw [ha, hb]
    · intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        refine ⟨((g.1 : G₁ ⧸ K₁), (g.2 : G₂ ⧸ K₂)), ?_⟩
        obtain ⟨c₁, h₁⟩ := QuotientGroup.mk_out_eq_mul K₁ g.1
        obtain ⟨c₂, h₂⟩ := QuotientGroup.mk_out_eq_mul K₂ g.2
        refine QuotientGroup.eq.2 ?_
        rw [Subgroup.mem_prod]
        simp only [h₁, h₂, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
        constructor
        · simpa using K₁.inv_mem c₁.2
        · simpa using K₂.inv_mem c₂.2)
variable (ρ : Representation ℂ (G₁ × G₂) V) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂)
noncomputable abbrev left : Representation ℂ G₁ V := ρ.comp (MonoidHom.inl G₁ G₂)
noncomputable abbrev right : Representation ℂ G₂ V := ρ.comp (MonoidHom.inr G₁ G₂)
variable {f : G₁ → ℂ} {f' : G₂ → ℂ}
end Product
end GlobalTheory.CompanionTheory.HeckeProduct


