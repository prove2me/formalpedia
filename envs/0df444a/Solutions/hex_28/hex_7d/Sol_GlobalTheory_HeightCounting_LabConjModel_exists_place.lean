-- Prove2me | solution 1 for GlobalTheory.HeightCounting.LabConjModel.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:34.947296+00:00
-- url     : https://prove2.me/submissions/04c6331f-0b01-4d56-ac56-74d51b291686

import Mathlib
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LabConj
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LpUnrNegOneSpec
import Definitions.hex_f6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPlacesOverOfIsConjPl
import Theorems.hex_75.hex_d9.Thm_GlobalTheory_HeightCounting_LabConjModel_exists_isConjPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.LabConjModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host NumberField IsDedekindDomain Polynomial
open GlobalTheory.WeilDeligne Pointwise
namespace GlobalTheory.HeightCounting.LabConjModel
theorem _root_.solution (D : D7) (k : Fin 2) :
    ∃ v w, IsConjPl D.host (D.naut.plGw k v) w ∧ ∀ v', w ≠ D.naut.plGw k v' := by
  have hpos : 0 < Fintype.card (D.nd.PlG k) := by
    rw [D.nd.card_PlG]; unfold Ranks.f Ranks.n; positivity
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 hpos
  obtain ⟨w, hw⟩ := exists_isConjPl (D.naut.plGw k v)
  exact ⟨v, w, hw, fun v' e => D.naut.plGw_nconj k v v' (e ▸ hw)⟩
end GlobalTheory.HeightCounting.LabConjModel
