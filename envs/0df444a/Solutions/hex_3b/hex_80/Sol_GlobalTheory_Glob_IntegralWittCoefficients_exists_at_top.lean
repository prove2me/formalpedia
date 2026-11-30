-- Prove2me | solution 1 for GlobalTheory.Glob.IntegralWittCoefficients.exists_at_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:26:04.296048+00:00
-- url     : https://prove2.me/submissions/82ce56cb-ba31-4e07-b632-22d64ea0661a

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_83.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDiscriminantTwelfthRootOfIdeal
import Theorems.hex_90.hex_1a.Thm_GlobalTheory_Glob_IntegralWittCoefficients_isCurveIdeal_top
import Theorems.hex_7f.hex_8f.Thm_GlobalTheory_Glob_IntegralWittCoefficients_coprime_absNorm_top
import Theorems.hex_a0.hex_df.Thm_GlobalTheory_Glob_IntegralWittCoefficients_exists_discriminantTwelfthRoot_of_ideal
import Theorems.hex_dc.hex_b1.Thm_GlobalTheory_Glob_IntegralWittCoefficients_nonempty_place
import Theorems.hex_9c.hex_74.Thm_GlobalTheory_Glob_IntegralWittCoefficients_exists_at
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients
namespace GlobalTheory.Glob.IntegralWittCoefficients
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] : ∃ (δ : ℂ) (g : G1 p), At D ⊤ δ g := by
  obtain ⟨lam⟩ := nonempty_place p
  obtain ⟨δ, hδ⟩ := exists_discriminantTwelfthRoot_of_ideal D ⊤
  obtain ⟨g, -, hg⟩ := exists_at D p lam ⊤ δ (isCurveIdeal_top D) (coprime_absNorm_top D p) hδ
  exact ⟨δ, g, hg⟩
end GlobalTheory.Glob.IntegralWittCoefficients
