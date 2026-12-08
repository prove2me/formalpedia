-- Prove2me | solution 3 for GlobalTheory.Glob.IntegralWittCoefficients.at_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:09:17.514484+00:00
-- url     : https://prove2.me/submissions/8807e56a-fd3e-42ef-87fa-4721ce5a5caa

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_83.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDiscriminantTwelfthRootOfIdeal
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
theorem solution (D : D7) {p : ℕ} [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : G1 p) :
    At D cc δ g ↔ GL3Theta.At D cc δ ⟨g.lam, g.abelian₂, g.C, g.wq, g.ex⟩ := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold GL3Theta.At; try unfold g.lam; try unfold g.C; first | tauto | simp_all | grind | aesop)
