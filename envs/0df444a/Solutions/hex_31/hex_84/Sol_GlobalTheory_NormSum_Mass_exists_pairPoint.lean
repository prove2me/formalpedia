-- Prove2me | solution 1 for GlobalTheory.NormSum.Mass.exists_pairPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:53.106131+00:00
-- url     : https://prove2.me/submissions/c6aa9e5b-03a3-427d-acdf-ee5c4342f794

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_f1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryExtension
import Definitions.hex_a8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitCharacterUnitaryGroup
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsPairPoint
import Theorems.hex_4c.hex_c1.Thm_GlobalTheory_NormSum_Mass_coord_pairPoint
import Theorems.hex_10.hex_20.Thm_GlobalTheory_NormSum_Mass_norm_pairPoint
import Theorems.hex_5c.hex_45.Thm_GlobalTheory_NormSum_exists_unramified_heckeU
import Theorems.hex_4e.hex_7d.Thm_GlobalTheory_TwoTorsionPt_exists_point


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Mass
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ}
namespace GlobalTheory.NormSum.Mass
theorem _root_.solution (D : D7) (k m : ℕ) :
    ∃ (δ t0 : ℂ) (P : Pair D ⊤ δ t0 1), P.a = 0 ∧ P.d = 2 * k ∧ (∀ τ, P.n τ = m) ∧ P.J = intG D P.d ∧
      (∀ h T, P.coord h T = 1) ∧ Nonempty (Tup D P.a P.d P.n) ∧ P.norm = (mass D (2 * k) : ℝ) := by
  obtain ⟨δ, hδ⟩ := exists_crv_top D
  obtain ⟨t0, ht⟩ := (GlobalTheory.TwoTorsionPt.exists_point D ⊤ δ hδ).1
  obtain ⟨χ, hχ, -⟩ := exists_unramified_heckeU D (2 * k) ((k : ℤ) + m) (even_two_mul k)
  exact ⟨δ, t0, pairPoint hδ ht k m χ hχ, rfl, rfl, fun _ => rfl, rfl, coord_pairPoint hδ ht k m χ hχ,
    ⟨fun τ j => ⟨Fin.elim0, fun i => i.elim0⟩⟩, norm_pairPoint hδ ht k m χ hχ⟩
end GlobalTheory.NormSum.Mass
