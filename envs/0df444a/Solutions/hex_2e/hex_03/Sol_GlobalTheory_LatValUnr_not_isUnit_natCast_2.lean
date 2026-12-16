-- Prove2me | solution 2 for GlobalTheory.LatValUnr.not_isUnit_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:43:16.18883+00:00
-- url     : https://prove2.me/submissions/14c80d7d-a444-4b32-a1bf-d3be4a1bec63

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_73.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerIntegralValuationLowerBoundIffForallEmbeddiStatement
import Definitions.hex_1a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotDvdDiscrIffRamificationIdx
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeValueIntegralityUnramifiedOfJetIntegralit
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.LatValUnr
namespace GlobalTheory.LatValUnr
theorem _root_.solution {E : Type} [Field E] [NumberField E] {d : ℕ} (hd : d.Prime) : ¬ IsUnit (d : 𝓞 E) := by
  intro h
  have h1 := h.map (Algebra.norm ℤ : 𝓞 E →* ℤ)
  rw [← map_natCast (algebraMap ℤ (𝓞 E)), Algebra.norm_algebraMap] at h1
  have hr : Module.finrank ℤ (𝓞 E) ≠ 0 := by
    rw [NumberField.RingOfIntegers.rank]; exact Module.finrank_pos.ne'
  rw [isUnit_pow_iff hr, Int.isUnit_iff] at h1
  rcases h1 with h1 | h1
  · exact hd.one_lt.ne' (by exact_mod_cast h1)
  · omega
end GlobalTheory.LatValUnr
