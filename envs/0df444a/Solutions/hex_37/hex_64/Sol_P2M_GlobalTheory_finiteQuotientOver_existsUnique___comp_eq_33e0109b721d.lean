-- Prove2me | solution 1 for P2M_GlobalTheory_finiteQuotientOver_existsUnique___comp_eq_33e0109b721d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:41:32.072868+00:00
-- url     : https://prove2.me/submissions/68939b00-f265-436b-9e98-e877a3a4c2d3

import Mathlib
import Definitions.hex_4d.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsInvariantSectionMemBasicOpenIff
import Definitions.hex_53.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsIsAffineOpenOfFiniteOpensProj
import Theorems.hex_2c.hex_60.Thm_P2M_GlobalTheory_finiteQuotientOver_comp___f6c10e03c4c2
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor


attribute [reassoc (attr := simp)] GlobalTheory.finiteQuotientOver.comp_π

set_option autoImplicit false
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory
variable {G : Type v} [Group G] {X Y Z : Scheme.{u}}
variable {S : Scheme.{u}} {X : Over S}
variable (ρ : G →* Aut X) [Finite G] [OrbitsInAffineOpens (overAction ρ)]
namespace GlobalTheory
namespace finiteQuotientOver
theorem _root_.solution {T : Over S} (f : X ⟶ T)
    (hf : ∀ g, (ρ g).hom ≫ f = f) :
    ∃! f' : finiteQuotientOver ρ ⟶ T, finiteQuotientOver.π ρ ≫ f' = f := by
  have hf' : ∀ g, (overAction ρ g).hom ≫ f.left = f.left := fun g ↦ by
    rw [overAction_hom, ← Over.comp_left, hf]
  refine ⟨Over.homMk (finiteQuotient.desc _ f.left hf') (finiteQuotient.hom_ext _ ?_), ?_, ?_⟩
  · simp [finiteQuotientOver]
  · apply Over.OverMorphism.ext
    exact finiteQuotient.π_desc _ _ hf'
  · intro y hy
    apply Over.OverMorphism.ext
    apply finiteQuotient.hom_ext
    have := congrArg (fun m ↦ m.left) hy
    exact this.trans (finiteQuotient.π_desc _ _ hf').symm
end finiteQuotientOver
end GlobalTheory
