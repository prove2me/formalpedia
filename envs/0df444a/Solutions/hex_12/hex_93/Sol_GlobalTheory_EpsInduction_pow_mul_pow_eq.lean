-- Prove2me | solution 1 for GlobalTheory.EpsInduction.pow_mul_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:23:55.113583+00:00
-- url     : https://prove2.me/submissions/3cccd70a-7798-450b-bf0c-8a65df459815

import Mathlib
import Definitions.hex_e4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalEmbeddingsTowerCompatibleStatement
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_47.hex_7d.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsGal
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_3d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVZpowDegEq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.EpsInduction
variable {K L Ω : Type} [Field Ω] [Field K] [NumberField K] [Algebra K Ω] [Field L] [NumberField L] [Algebra L Ω] {A : ValuationSubring Ω}
namespace GlobalTheory.EpsInduction
theorem _root_.solution [IsAlgClosed Ω] {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') {σ : G K Ω} {σ' : G L Ω}
    (hσ : ∀ z, σ z = σ' z) {a b c e : ℕ} (H : ActsAs A q σ a b) (H' : ActsAs A q' σ' c e) :
    q ^ a * q' ^ e = q' ^ c * q ^ b := by
  have key : ∀ x, A.valuation x ≤ 1 → A.valuation (x ^ (q ^ a * q' ^ e) - x ^ (q' ^ c * q ^ b)) < 1 := by
    intro x hx
    have hy := val_apply_le_one H.1 hx
    have h1 := cong_pow (val_pow_le_one hy _) (val_pow_le_one hx _) (H.2 x hx) (q' ^ e)
    have h2 := H'.2 x hx
    rw [← hσ] at h2
    have h3 := cong_pow (val_pow_le_one hy _) (val_pow_le_one hx _) h2 (q ^ b)
    rw [← pow_mul, ← pow_mul] at h1 h3
    rw [mul_comm (q' ^ e)] at h3
    exact cong_trans (cong_symm h1) h3
  rcases lt_trichotomy (q ^ a * q' ^ e) (q' ^ c * q ^ b) with hlt | heq | hlt
  · obtain ⟨x, hx, hx'⟩ := exists_not_cong_pow (A := A) (by positivity) hlt
    exact absurd (cong_symm (key x hx)) hx'
  · exact heq
  · obtain ⟨x, hx, hx'⟩ := exists_not_cong_pow (A := A) (by positivity) hlt
    exact absurd (key x hx) hx'
end GlobalTheory.EpsInduction
