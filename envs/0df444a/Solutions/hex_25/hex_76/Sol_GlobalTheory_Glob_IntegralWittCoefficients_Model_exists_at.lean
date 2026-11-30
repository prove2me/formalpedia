-- Prove2me | solution 1 for GlobalTheory.Glob.IntegralWittCoefficients.Model.exists_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:55:34.865158+00:00
-- url     : https://prove2.me/submissions/e25ad114-c537-443e-bcd4-6fc32527b617

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_0a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyLiftObj
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_48.hex_84.Thm_GlobalTheory_GenusOneDatum_exists_genusOne_datum
import Theorems.hex_c3.hex_eb.Thm_GlobalTheory_UnitModel_modelEx_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.Glob.IntegralWittCoefficients.Model
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
namespace GlobalTheory.Glob.IntegralWittCoefficients.Model
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (cc : Ideal (𝓞 D.host.K))
    (h1 : IsCurveIdeal D cc) (h3 : Nat.Coprime (Ideal.absNorm cc) p) :
    ∃ (δ : ℂ) (g : G1 p), At D cc δ g ∧ g.lam = lam := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (TaylorLogMetric.discr (lamOf D cc 1)) (n := 12) (by norm_num)
  obtain ⟨g, hg, hl, -⟩ := GlobalTheory.GenusOneDatum.exists_genusOne_datum D (GlobalTheory.UnitModel.modelEx_holds D) p lam cc δ
    ⟨h1, hδ⟩ h3
  exact ⟨δ, ofRec g, hg, hl⟩
end GlobalTheory.Glob.IntegralWittCoefficients.Model
