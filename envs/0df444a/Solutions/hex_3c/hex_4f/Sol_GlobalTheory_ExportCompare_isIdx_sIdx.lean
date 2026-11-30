-- Prove2me | solution 1 for GlobalTheory.ExportCompare.isIdx_sIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:19:01.884513+00:00
-- url     : https://prove2.me/submissions/835eac2e-27f8-4976-a640-c4016f446506

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_c9.hex_89.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ToricLatticeDenominators
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodPartMemBasisSeries
import Theorems.hex_fa.hex_fd.Thm_GlobalTheory_ExportCompare_isLattice_inside
import Theorems.hex_9c.hex_4f.Thm_GlobalTheory_ExportCompare_eq_sIdx_of_isIdx
import Theorems.hex_a5.hex_b8.Thm_GlobalTheory_exists_linearEquiv_map_eq_of_isLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {W : Type} [AddCommGroup W] [Module (FractionRing R) W] [Module R W]
  [IsScalarTower R (FractionRing R) W]
namespace GlobalTheory.ExportCompare
theorem _root_.solution (l : ℕ) {V : Submodule (FractionRing R) W} {L₁ L₂ : Submodule R W}
    (h₁ : ToricLatticeDenominators.IsLatIn V L₁) (h₂ : ToricLatticeDenominators.IsLatIn V L₂) :
    ToricLatticeDenominators.IsIdx l V L₁ L₂ (Formalism.MainNotions.IntegralHeckeForms.sIdx l L₁ L₂) := by
  suffices h : ∃ x, ToricLatticeDenominators.IsIdx l V L₁ L₂ x by
    obtain ⟨x, hx⟩ := h
    rw [← eq_sIdx_of_isIdx hx]; exact hx
  have := isLattice_inside h₁
  have := isLattice_inside h₂
  obtain ⟨g, e₃⟩ := exists_linearEquiv_map_eq_of_isLattice (FractionRing R) (inside V L₁) (inside V L₂)
  refine ⟨_, h₁, h₂, g, fun v => ?_, rfl⟩
  change v ∈ inside V L₁ ↔ g v ∈ inside V L₂
  rw [← e₃]
  constructor
  · intro hv; exact ⟨v, hv, rfl⟩
  · rintro ⟨w, hw, e⟩
    have : w = v := g.injective e
    exact this ▸ hw
end GlobalTheory.ExportCompare
