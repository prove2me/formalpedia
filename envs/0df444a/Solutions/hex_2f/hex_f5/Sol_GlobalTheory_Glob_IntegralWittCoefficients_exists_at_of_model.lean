-- Prove2me | solution 1 for GlobalTheory.Glob.IntegralWittCoefficients.exists_at_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:42:36.556285+00:00
-- url     : https://prove2.me/submissions/b122054e-ddd2-480c-ba05-b8da14310ca7

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_83.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDiscriminantTwelfthRootOfIdeal
import Theorems.hex_ec.hex_da.Thm_GlobalTheory_Glob_IntegralWittCoefficients_exists_ok_of_isModelU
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
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
    (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (h1 : IsCurveIdeal D cc)
    (h2 : Nat.Coprime (Ideal.absNorm cc) p) (h3 : IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    (hM : ∃ C, IsModelU lam (lamOf D cc δ) C) :
    ∃ g : G1 p, g.lam = lam ∧ At D cc δ g := by
  obtain ⟨C, hC⟩ := hM
  obtain ⟨wq, ex, hok⟩ := exists_ok_of_isModelU p lam _ C hC
  exact ⟨⟨lam, lamOf D cc δ, C, wq, ex⟩, rfl, h1, h2, h3, rfl, hok⟩
end GlobalTheory.Glob.IntegralWittCoefficients
