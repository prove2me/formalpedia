-- Prove2me | solution 1 for GlobalTheory.LevelCompare.Matches.inGam_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:19.871662+00:00
-- url     : https://prove2.me/submissions/d442ef96-9149-426f-9c0f-cca5c6700df2

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_7f.hex_2c.Thm_GlobalTheory_LevelCompare_Matches_trivAt_iff
import Theorems.hex_bd.hex_0b.Thm_GlobalTheory_LevelCompare_Matches_simGroup_iff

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
namespace GlobalTheory.LevelCompare
namespace Matches
theorem _root_.solution (hpq : 1 ≤ D.p + D.q) {g : Sim D} {u : Lhat D ≃ₗ[Zhat] Lhat D} (h : Matches g u)
    (l l₂ : Level H) : g.InGam l l₂ ↔ u ∈ relGroup D l l₂ := by
  rw [relGroup, Subgroup.mem_inf, ← h.simGroup_iff hpq, ← h.trivAt_iff]
  rfl
end Matches
end GlobalTheory.LevelCompare
