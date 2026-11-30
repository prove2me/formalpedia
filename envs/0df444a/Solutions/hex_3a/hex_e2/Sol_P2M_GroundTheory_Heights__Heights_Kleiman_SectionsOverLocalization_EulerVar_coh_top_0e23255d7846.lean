-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_EulerVar_coh_top_0e23255d7846
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:11.054652+00:00
-- url     : https://prove2.me/submissions/d9c6aaac-9850-4d02-9aaf-ab565951ed73

import Mathlib
import Definitions.hex_0d.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcSubsingletonOfBlock
import Definitions.hex_db.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DegZero
import Definitions.hex_22.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechSES
import Definitions.hex_af.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDDeg
import Definitions.hex_a2.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SnapperComponentMulX
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_49.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcEqCoh
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart CechC)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.EulerVar
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.EulerVar
theorem _root_.solution {M : Type} [AddCommGroup M] [Module (MRingOver F ι) M] [Module F M]
    [IsScalarTower F (MRingOver F ι) M] (𝓜 : (K → ℤ) → Submodule F M) (c : K → ℤ) :
    Subsingleton (EulerSES.coh (fun n => KH.cechCc ι 𝓜 c n) (fun n => (KH.cechD F ι M n).restrictScalars F)
      (∑ k, (Fintype.card (ι k) - 1) + 1)) := by
  have hI : ∀ I : KH.Cell K ι (∑ k, (Fintype.card (ι k) - 1) + 1), False := fun I => by
    have h1 : ∑ k, ((I.1 k).card - 1) ≤ ∑ k, (Fintype.card (ι k) - 1) :=
      Finset.sum_le_sum fun k _ => Nat.sub_le_sub_right (Finset.card_le_univ _) 1
    have := I.2.2
    omega
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  congr 1
  exact Subtype.ext (funext fun I => (hI I).elim)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.EulerVar
