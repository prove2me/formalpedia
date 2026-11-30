-- Prove2me | solution 1 for PeterfalviProblem.layerFieldHom_two_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:37.236776+00:00
-- url     : https://prove2.me/submissions/81914ec0-1847-42f0-88b4-a8e73b71c5c1

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_a6.hex_77.Thm_PeterfalviProblem_layerFieldHom_two_eq
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.normOneMulAction_apply


attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_pow
attribute [local simp] PeterfalviProblem.layerFieldHom_apply

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (p₀ p₁ z : normOneUnits p q) (hpp : normOneVal p₀ = normOneVal p₁ + 1) :
    layerFieldHom data 2 (Multiplicative.ofAdd (normOneVal z))
      = (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal (p₀ ^ e * z ^ e))))⁻¹ *
        layerFieldHom data 1 (Multiplicative.ofAdd
          ((normOneVal (p₁ ^ (e * e)) - normOneVal (p₀ ^ (e * e))) * normOneVal (z ^ (e * e)))) *
        layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal (p₁ ^ e * z ^ e))) := by
  -- split `z = p₀ z - p₁ z` in the third layer
  have hsplit : normOneVal z = normOneVal (p₀ * z) + -normOneVal (p₁ * z) := by
    simp only [normOneVal_mul, hpp]
    ring
  have hd : layerFieldHom data 2 (Multiplicative.ofAdd (normOneVal z))
      = layerFieldHom data 2 (Multiplicative.ofAdd (normOneVal (p₀ * z))) *
        (layerFieldHom data 2 (Multiplicative.ofAdd (normOneVal (p₁ * z))))⁻¹ := by
    rw [← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, hsplit]
  rw [hd, layerFieldHom_two_eq data hp hexp (p₀ * z), layerFieldHom_two_eq data hp hexp (p₁ * z)]
  -- merge the two second-layer factors
  simp only [mul_inv_rev, inv_inv, mul_pow, normOneVal_mul, normOneVal_pow]
  have hb : (layerFieldHom data 1 (Multiplicative.ofAdd
        (normOneVal p₀ ^ (e * e) * normOneVal z ^ (e * e))))⁻¹ *
      layerFieldHom data 1 (Multiplicative.ofAdd
        (normOneVal p₁ ^ (e * e) * normOneVal z ^ (e * e)))
      = layerFieldHom data 1 (Multiplicative.ofAdd
        ((normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)) * normOneVal z ^ (e * e))) := by
    rw [← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
    congr 2
    ring
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, hb]
end PeterfalviProblem
