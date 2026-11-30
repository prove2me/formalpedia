-- Prove2me | solution 1 for GlobalTheory.PlaceApprox.approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:49:50.757354+00:00
-- url     : https://prove2.me/submissions/64c778cb-e859-45b6-a23e-bee6defa1a04

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
import Theorems.hex_7f.hex_73.Thm_GlobalTheory_PlaceApprox_exists_padicInt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7a.hex_2b.Thm_GlobalTheory_PlaceComponents_atPbar_eq
import Theorems.hex_03.hex_6a.Thm_P2M_GlobalTheory_PlaceComponents_atP__5e31d0db40b5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open GlobalTheory GlobalTheory.PlaceApprox
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace GlobalTheory.PlaceApprox
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]),
    (∀ m : ℕ, ∃ ε : 𝓞 D.host.K, IsIdem D lam m ε) → ∀ c : D.host.K,
      (‖atP D lam c‖ ≤ 1 → ∀ n : ℕ, ∃ k : ℕ, k < p ^ n ∧ ‖atP D lam c - (k : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ))) ∧
      (‖atPbar D lam c‖ ≤ 1 → ∃ z : ℤ_[p], zc z = atPbar D lam c) := by
  intro D p _ lam h c
  rw [atP₂, atPbar_eq]
  refine ⟨fun hc n => ?_, fun hc => exists_padicInt D lam h (conjK D c) hc⟩
  obtain ⟨z, hz⟩ := exists_padicInt D lam h c hc
  refine ⟨z.appr n, z.appr_lt n, ?_⟩
  have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (z.appr_spec n)
  have h2 : homP D lam c - (z.appr n : ℂ_[p]) =
      algebraMap ℚ_[p] ℂ_[p] ((z - (z.appr n : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
    rw [← hz, PadicInt.coe_sub, map_sub, PadicInt.coe_natCast, map_natCast]; rfl
  rw [h2, norm_algebraMap']
  exact h1
end GlobalTheory.PlaceApprox
