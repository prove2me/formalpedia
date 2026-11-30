-- Prove2me | solution 1 for GlobalTheory.AdeleBaseChange.exists_map_eq_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:25:53.499522+00:00
-- url     : https://prove2.me/submissions/5b08ae48-f602-4c9d-9ccb-8f8f5582a027

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Theorems.hex_6a.hex_a5.Thm_GlobalTheory_AdeleBaseChange_exists_int_of_mem
import Theorems.hex_87.hex_87.Thm_GlobalTheory_AdeleBaseChange_exists_limit
import Theorems.hex_c9.hex_70.Thm_GlobalTheory_AdeleBaseChange_map_tmul_one
import Theorems.hex_49.hex_6e.Thm_GlobalTheory_AdeleBaseChange_map_mem_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_4e.Thm_Formalism_UG_P_levelaf_tmul_mem
import Theorems.hex_8e.hex_ac.Thm_GlobalTheory_AdLat_integral_finiteAdele_complete_separated
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat
import Theorems.hex_0c.hex_f0.Thm_GlobalTheory_Idele_exists_limit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV Formalism.UG Formalism.UG.P
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {ι : AfE F E →+* FiniteAdeleRing (𝓞 E) E}
  (hι : ∀ x a, ι (x ⊗ₜ[F] a) = algebraMap E _ x * adMap F E a)
include hι
namespace GlobalTheory.AdeleBaseChange
theorem _root_.solution {s : FiniteAdeleRing (𝓞 E) E} (hs : s ∈ intAd E) : ∃ y, ι y = s := by
  have h0 : ∀ N : ℕ, ∃ (x : 𝓞 E) (a : FiniteAdeleRing (𝓞 E) E), a ∈ intAd E ∧
      (0 < N → s = algebraMap E _ (algebraMap (𝓞 E) E x) + N • a) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, 0, zero_mem _, fun h => absurd h (lt_irrefl _)⟩
    · obtain ⟨x, a, ha, e⟩ := (GlobalTheory.AdLat.strong_approximation_mod_nat E N hN).2 s hs
      exact ⟨x, a, ha, fun _ => e⟩
  choose x a ha hxa using h0
  have hinv : ∀ N : ℕ, 0 < N → ∀ z : FiniteAdeleRing (𝓞 E) E,
      algebraMap E _ (N : E)⁻¹ * (N • z) = z := by
    intro N hN z
    rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap E (FiniteAdeleRing (𝓞 E) E)),
      ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), map_one, one_mul]
  obtain ⟨D, hD, y, hy⟩ := exists_limit (F := F)
    (fun N => algebraMap (𝓞 E) E (x N) ⊗ₜ[F] (1 : FiniteAdeleRing (𝓞 F) F))
    (fun N => levelaf_tmul_mem _ (one_mem _)) (fun N m hN hm => by
      have e1 := hxa N hN
      have e2 := hxa (N * m) (Nat.mul_pos hN hm)
      have e3 : algebraMap E (FiniteAdeleRing (𝓞 E) E) ((N : E)⁻¹ *
          (algebraMap (𝓞 E) E (x (N * m)) - algebraMap (𝓞 E) E (x N))) = a N - m • a (N * m) := by
        rw [map_mul, ← hinv N hN (a N - m • a (N * m)), map_sub]
        congr 1
        rw [smul_sub, smul_smul]
        linear_combination e1 - e2
      obtain ⟨o, ho⟩ := exists_int_of_mem (e3 ▸ sub_mem (ha N) (nsmul_mem (ha (N * m)) m))
      refine ⟨_, levelaf_tmul_mem o (one_mem _), ?_⟩
      rw [TensorProduct.smul_tmul', ← TensorProduct.add_tmul, ho, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), one_mul, add_sub_cancel])
  have hz : ι y - D • s = 0 := by
    refine (GlobalTheory.AdLat.integral_finiteAdele_complete_separated E).1 _ fun N hN => ?_
    obtain ⟨w, hw, e⟩ := hy N hN
    refine ⟨ι w - D • a N, sub_mem (map_mem_int hι hw) (nsmul_mem (ha N) D), ?_⟩
    rw [e, map_add, map_nsmul, map_nsmul, map_tmul_one hι]
    conv_lhs => rw [hxa N hN]
    rw [smul_add, smul_sub, smul_comm D N]
    abel
  refine ⟨(D : E)⁻¹ ⊗ₜ[F] 1 * y, ?_⟩
  rw [map_mul, map_tmul_one hι, sub_eq_zero.1 hz, hinv D hD]
end GlobalTheory.AdeleBaseChange
