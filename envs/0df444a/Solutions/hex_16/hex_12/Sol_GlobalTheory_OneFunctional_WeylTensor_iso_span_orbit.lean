-- Prove2me | solution 1 for GlobalTheory.OneFunctional.WeylTensor.iso_span_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:11:30.535237+00:00
-- url     : https://prove2.me/submissions/b6f9761c-32f0-4954-b2b2-0e88bcdf7959

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_e3.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorMvPolynomialProdEquivStatement
import Definitions.hex_1a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterIrrIsoWeylRep
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.WeylTensor
namespace GlobalTheory.OneFunctional.WeylTensor
theorem _root_.solution {G V W : Type} [Monoid G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (χ : G →* ℂˣ) (j : V →ₗ[ℂ] W) (hj : Function.Injective j)
    (he : ∀ g x, j (ρ g x) = (χ g : ℂ) • σ g (j x)) (v : V)
    (hv : Submodule.span ℂ (Set.range fun g : G => ρ g v) = ⊤) (w : W) (hw : j v = w) :
    Iso ρ (twist χ (Representation.subrepresentation σ (Submodule.span ℂ (Set.range fun g : G => σ g w))
      (span_orbit_le σ w))) := by
  have hjS : ∀ x, j x ∈ Submodule.span ℂ (Set.range fun g : G => σ g w) := by
    have hle : Submodule.span ℂ (Set.range fun g : G => ρ g v) ≤
        (Submodule.span ℂ (Set.range fun g : G => σ g w)).comap j := by
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      show j (ρ g v) ∈ Submodule.span ℂ (Set.range fun g : G => σ g w)
      rw [he, hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    intro x
    exact hle (by rw [hv]; exact Submodule.mem_top)
  have hsurj : Submodule.span ℂ (Set.range fun g : G => σ g w) ≤ LinearMap.range j := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    refine LinearMap.mem_range.2 ⟨((χ g)⁻¹ : ℂˣ) • ρ g v, ?_⟩
    rw [Units.smul_def, map_smul, he, hw, smul_smul, Units.inv_mul, one_smul]
  let e : V ≃ₗ[ℂ] Submodule.span ℂ (Set.range fun g : G => σ g w) :=
    LinearEquiv.ofBijective (j.codRestrict _ hjS)
      ⟨fun x y hxy => hj (congrArg Subtype.val hxy), fun y => by
        obtain ⟨x, hx⟩ := LinearMap.mem_range.1 (hsurj y.2)
        exact ⟨x, Subtype.ext hx⟩⟩
  refine ⟨e, fun g x => Subtype.ext ?_⟩
  change j (ρ g x) = (χ g : ℂ) • σ g (j x)
  exact he g x
end GlobalTheory.OneFunctional.WeylTensor
