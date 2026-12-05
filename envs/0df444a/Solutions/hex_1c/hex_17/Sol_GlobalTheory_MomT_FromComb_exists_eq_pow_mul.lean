-- Prove2me | solution 1 for GlobalTheory.MomT.FromComb.exists_eq_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:05:26.401242+00:00
-- url     : https://prove2.me/submissions/b8c1f172-3d7b-48df-bd15-60fb81f87186

import Mathlib
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
import Definitions.hex_64.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousCharacter
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceOne
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAllOfJetMomR
import Theorems.hex_aa.hex_9d.Thm_GlobalTheory_IntegralAtBothPrimes_exists_coprime_mul_integral
import Theorems.hex_b2.hex_cc.Thm_GlobalTheory_MomT_FromComb_norm_p_pow
import Theorems.hex_7a.hex_2b.Thm_GlobalTheory_PlaceComponents_atPbar_eq
import Theorems.hex_88.hex_21.Thm_GlobalTheory_PlaceComponents_lamC_emb
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield
namespace GlobalTheory.PlaceComponents
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
private theorem portHelper5e31d0db40b5 (c : D.host.K) : atP D lam c = homP D lam c := lamC_emb D lam _ _
end GlobalTheory.PlaceComponents
end
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.FromComb
variable {D : D7} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem solution (n : ℕ) (u : 𝓞 D.host.K) (h1 : ‖homP D lam (u : D.host.K)‖ ≤ (p : ℝ) ^ (-(n : ℤ)))
    (h2 : ‖homPbar D lam (u : D.host.K)‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    ∃ v : 𝓞 D.host.K, (u : D.host.K) = (p : D.host.K) ^ n * (v : D.host.K) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : D.host.K) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast hp.pos) _
  obtain ⟨s, hs, z, hz⟩ := GlobalTheory.IntegralAtBothPrimes.exists_coprime_mul_integral D p lam ((u : D.host.K) / (p : D.host.K) ^ n)
    (by rw [GlobalTheory.PlaceComponents.portHelper5e31d0db40b5, map_div₀, map_pow, map_natCast, norm_div, norm_p_pow, div_le_one hpos]; exact h1)
    (by rw [atPbar_eq, map_div₀, map_pow, map_natCast, norm_div, norm_p_pow, div_le_one hpos]; exact h2)
  obtain ⟨a, b, h⟩ := Nat.isCoprime_iff_coprime.2 (hs.pow_right n)
  have h' : (a : D.host.K) * s + b * (p : D.host.K) ^ n = 1 := by exact_mod_cast h
  refine ⟨a * z + b * u, ?_⟩
  rw [RingOfIntegers.coe_eq_algebraMap] at hz
  simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast] at hz ⊢
  rw [← hz]
  field_simp
  linear_combination (-(u : D.host.K)) * h'
