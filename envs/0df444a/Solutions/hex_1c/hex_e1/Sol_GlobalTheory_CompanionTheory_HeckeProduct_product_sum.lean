-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeProduct.product_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T12:37:04.400252+00:00
-- url     : https://prove2.me/submissions/a48e403a-8b71-412b-a357-674bc90fa9be

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_7a.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportConvolutionTriple
import Theorems.hex_a5.hex_45.Thm_GlobalTheory_CompanionTheory_HeckeProduct_out_invariant
import Theorems.hex_5a.hex_a3.Thm_GlobalTheory_CompanionTheory_HeckeProduct_heckeSum_eq_sum
import Theorems.hex_22.hex_b1.Thm_GlobalTheory_CompanionTheory_HeckeProduct_left_right_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeProduct
variable {G₁ G₂ V : Type} [Group G₁] [Group G₂] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ (G₁ × G₂) V) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂)
variable {f : G₁ → ℂ} {f' : G₂ → ℂ}
namespace GlobalTheory.CompanionTheory.HeckeProduct
theorem _root_.solution (hf : (Function.support fun q : G₁ ⧸ K₁ => f q.out).Finite)
    (hf' : (Function.support fun q : G₂ ⧸ K₂ => f' q.out).Finite)
    (hr : ∀ k ∈ K₁, ∀ g, f (g * k) = f g) (hr' : ∀ k ∈ K₂, ∀ g, f' (g * k) = f' g)
    (u : V) (hu : ∀ k ∈ K₁.prod K₂, ρ k u = u) :
    ∑ᶠ q : (G₁ × G₂) ⧸ K₁.prod K₂, (f q.out.1 * f' q.out.2) • ρ q.out u
      = heckeSum (left ρ) K₁ f (heckeSum (right ρ) K₂ f' u) := by
  have hF : ∀ g, ∀ c ∈ K₁.prod K₂, (fun g : G₁ × G₂ => (f g.1 * f' g.2) • ρ g u) (g * c)
      = (fun g : G₁ × G₂ => (f g.1 * f' g.2) • ρ g u) g := by
    intro g c hc
    have hc' := Subgroup.mem_prod.1 hc
    simp only [map_mul, Module.End.mul_apply, hu c hc, Prod.fst_mul, Prod.snd_mul,
      hr c.1 hc'.1, hr' c.2 hc'.2]
  rw [← finsum_comp_equiv (cosetPairEquiv K₁ K₂)]
  have h1 : ∀ p : (G₁ ⧸ K₁) × (G₂ ⧸ K₂),
      (f ((cosetPairEquiv K₁ K₂ p).out.1) * f' ((cosetPairEquiv K₁ K₂ p).out.2)) •
        ρ (cosetPairEquiv K₁ K₂ p).out u = (f p.1.out * f' p.2.out) • ρ (p.1.out, p.2.out) u :=
    fun p => out_invariant (K₁.prod K₂) (fun g : G₁ × G₂ => (f g.1 * f' g.2) • ρ g u) hF
      (p.1.out, p.2.out)
  rw [finsum_congr h1, finsum_eq_sum_of_support_subset (s := hf.toFinset ×ˢ hf'.toFinset) _ ?_,
    Finset.sum_product, heckeSum_eq_sum _ K₁ hf]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [heckeSum_eq_sum _ K₂ hf', map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [left_right_mul, map_smul, smul_smul]
  · rintro ⟨a, b⟩ hp
    simp only [Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_prod, Function.mem_support]
    constructor
    · intro h0; exact hp (by simp [h0])
    · intro h0; exact hp (by simp [h0])
end GlobalTheory.CompanionTheory.HeckeProduct
