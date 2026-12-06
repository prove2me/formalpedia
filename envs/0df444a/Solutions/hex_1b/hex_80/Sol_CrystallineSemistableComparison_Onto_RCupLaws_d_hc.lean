-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.RCupLaws.d_hc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:35:52.05911+00:00
-- url     : https://prove2.me/submissions/52c619b7-e743-424b-aa27-fe676b3e3459

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_74.hex_5b.Thm_CrystallineSemistableComparison_Onto_RCupLaws_phi_face
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RCupLaws
open GlobalTheory.EtC
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
variable (P : CH.Pairing F₁ F₂ F₃) {p q : ℕ} (f : CH.Cn F₁ p) (g : CH.Cn F₂ q)
namespace CrystallineSemistableComparison.Onto.RCupLaws
theorem _root_.solution {N : ℕ} (c : Pr N →₀ ℤ) (s : ComposableArrows C (N + 1)) :
    CH.d F₃ N (hc P f g c) s = phi P f g s (Pr.bd c) := by
  change ∑ i : Fin (N + 2), (-1 : ℤ) ^ (i : ℕ) • (F₃.map (GlobalTheory.CatH.toLast i s)).hom (phi P f g (GlobalTheory.CatH.face i s) c) = _
  rw [Pr.bd, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← phi_face]
end CrystallineSemistableComparison.Onto.RCupLaws
