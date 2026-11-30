-- Prove2me | solution 1 for GlobalTheory.LevelCompare.levelMaps_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:37:31.786973+00:00
-- url     : https://prove2.me/submissions/949d9ff8-6359-42bc-8413-259a25b6bcb2

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_11.hex_f0.Thm_GlobalTheory_LevelCompare_levelMap_unique
import Theorems.hex_da.hex_86.Thm_GlobalTheory_LevelCompare_covering_iff
import Theorems.hex_c0.hex_0a.Thm_GlobalTheory_LevelCompare_eq_inclusion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {l l₂ : Level H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution (hpq : 1 ≤ D.p + D.q) :
    ToroidalLevelCompatibility (H := H) (D := D) ↔ ∀ (l l₂ : Level H) (h : l.Dvd l₂) (Xo : Moduli D l) (Xo₂ : Moduli D l₂),
      ∃ (π : Xo₂.X ⟶ Xo.X) (hπ : IsOver h Xo Xo₂ π), PullsBack Xo Xo₂ π ∧
        (∀ π' : Xo₂.X ⟶ Xo.X, IsOver h Xo Xo₂ π' → PullsBack Xo Xo₂ π' → π' = π) ∧
        IsLevelCovering h hπ := by
  refine forall₂_congr fun l l₂ => ⟨fun k h Xo Xo₂ => ?_, fun k Xo Xo₂ h => ?_⟩
  · obtain ⟨r, j, m, hj, hr, h₁, h₂, hcov⟩ := k Xo Xo₂ h
    obtain rfl := eq_inclusion h hj
    exact ⟨r, hr, ⟨m, h₁, h₂⟩, fun π' a b => levelMap_unique h Xo Xo₂ hr a ⟨m, h₁, h₂⟩ b,
      (covering_iff hpq h hr).1 hcov⟩
  · obtain ⟨r, hr, ⟨m, h₁, h₂⟩, -, hcov⟩ := k h Xo Xo₂
    exact ⟨r, _, m, IntermediateField.coe_inclusion (KA_le h), hr, h₁, h₂, (covering_iff hpq h hr).2 hcov⟩
end GlobalTheory.LevelCompare
