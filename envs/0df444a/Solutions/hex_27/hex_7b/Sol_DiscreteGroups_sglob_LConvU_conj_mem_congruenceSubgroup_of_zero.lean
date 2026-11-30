-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvU.conj_mem_congruenceSubgroup_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:32:45.740179+00:00
-- url     : https://prove2.me/submissions/6b200504-a37d-4e81-b81b-00e8193c82e9

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_70.hex_c8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifA
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB
import Theorems.hex_3b.hex_db.Thm_DiscreteGroups_sglob_LConvU_diagPow_conj_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_13.hex_74.Thm_GroundTheory_Automorphic_Parabolic_diagPow_conj_apply
import Theorems.hex_45.hex_d3.Thm_GroundTheory_Automorphic_Parabolic_mem_congruenceSubgroup_of_le
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvU
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan
  GroundTheory.Automorphic.Parabolic ValuativeRel Matrix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace DiscreteGroups.sglob.LConvU
theorem _root_.solution {r : ℕ} (c : Fin n → ℤ) (H : Subgroup (GL (Fin n) F))
    (hH : H ≤ GLnLocal.congruenceSubgroup F n r) (hz : ∀ x ∈ H, ∀ i j, c i < c j → x i j = 0)
    {x : GL (Fin n) F} (hx : x ∈ H) :
    diagPow F n c * x * (diagPow F n c)⁻¹ ∈ GLnLocal.congruenceSubgroup F n r := by
  have hb : ∀ y ∈ H, ∀ i j, valuation F
      (((diagPow F n c * y * (diagPow F n c)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j -
        (1 : Matrix (Fin n) (Fin n) F) i j) ≤ valuation F (GLnLocal.uniformizer F : F) ^ r := by
    intro y hy i j
    have hyK := ((GLnLocal.mem_congruenceSubgroup_iff F n).1 (hH hy)).2 i j
    rw [diagPow_conj_apply]
    by_cases hij : i = j
    · subst hij
      rw [mul_comm ((GLnLocal.uniformizer F : F) ^ c i), mul_assoc,
        ← zpow_add₀ (GroundTheory.Automorphic.Cartan.uniformizer_ne_zero F), add_neg_cancel, zpow_zero,
        mul_one]
      exact hyK
    · rw [one_apply_ne hij, sub_zero] at hyK ⊢
      by_cases hlt : c i < c j
      · rw [hz y hy i j hlt, mul_zero, zero_mul, map_zero]
        exact zero_le
      · rw [not_lt] at hlt
        obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt)
        have he : (GLnLocal.uniformizer F : F) ^ c i * y i j * (GLnLocal.uniformizer F : F) ^ (-c j) =
            (GLnLocal.uniformizer F : F) ^ d * y i j := by
          rw [mul_comm _ (y i j), mul_assoc,
            ← zpow_add₀ (GroundTheory.Automorphic.Cartan.uniformizer_ne_zero F), ← sub_eq_add_neg, hd,
            zpow_natCast, mul_comm]
        rw [he, map_mul, map_pow]
        calc valuation F (GLnLocal.uniformizer F : F) ^ d * valuation F (y i j)
            ≤ 1 * valuation F (y i j) := by
              gcongr
              exact pow_le_one' (GLnLocal.valuation_uniformizer_lt_one F).le d
          _ = valuation F (y i j) := one_mul _
          _ ≤ _ := hyK
  apply mem_congruenceSubgroup_of_le
  · exact hb x hx
  · have he : (diagPow F n c * x * (diagPow F n c)⁻¹)⁻¹ = diagPow F n c * x⁻¹ * (diagPow F n c)⁻¹ := by
      group
    rw [he]
    exact hb x⁻¹ (H.inv_mem hx)
end DiscreteGroups.sglob.LConvU
