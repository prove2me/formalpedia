-- Prove2me | solution 1 for GlobalTheory.LevelCompare.Matches.levAut_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:28:52.270996+00:00
-- url     : https://prove2.me/submissions/869623cd-43a4-4076-847d-09610e540c1b

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_44.hex_b8.Thm_GlobalTheory_LevelCompare_Matches_congr_iff
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_LevelCompare_level_pos
import Theorems.hex_b4.hex_43.Thm_GlobalTheory_LevelCompare_level_mem
import Theorems.hex_74.hex_95.Thm_GlobalTheory_LevelCompare_eta_congr
import Theorems.hex_9e.hex_43.Thm_GlobalTheory_LevelCompare_etaA_congr
import Theorems.hex_f1.hex_9a.Thm_GlobalTheory_LevelFibre_level_pos
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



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
namespace Matches
theorem _root_.solution {g : Sim D} {u : Lhat D ≃ₗ[Zhat] Lhat D} (h : Matches g u) (Xo : Moduli D l)
    (ρ : Xo.X ≅ Xo.X) : Xo.LevAut g ρ ↔ ρ.hom ≫ Xo.s = Xo.s ∧ ChangesLevelBy Xo u ρ.hom := by
  have e₁ := h.congr_iff (level_pos l) (level_mem l)
  have e₂ := h.congr_iff l.A_pos (Ideal.mem_span_singleton_self _)
  refine and_congr_right fun _ => exists_congr fun m => and_congr ?_ ?_
  · exact ⟨fun k a b hab => by rw [← eta_congr Xo.univ ((e₁ a b).1 hab)]; exact k a,
      fun k a => k a _ ((e₁ a _).2 (by simp))⟩
  · exact ⟨fun k a b hab => by rw [← etaA_congr Xo.univ ((e₂ a b).1 hab)]; exact k a,
      fun k a => k a _ ((e₂ a _).2 (by simp))⟩
end Matches
end GlobalTheory.LevelCompare
