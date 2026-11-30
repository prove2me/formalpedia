-- Prove2me | solution 1 for PeterfalviProblem.skewPair_edge_weight_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:37:08.775059+00:00
-- url     : https://prove2.me/submissions/3e29a169-d5da-48f3-af27-7077b775b7fc

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Theorems.hex_db.hex_52.Thm_PeterfalviProblem_Paley_pow_injective_of_cube
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution {e : ℕ}
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    {p₀ p₁ : normOneUnits p q} (hpp : normOneVal p₀ = normOneVal p₁ + 1) :
    normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e) ≠ 0 := by
  intro h0
  have hpow : (normOneVal p₁ ^ e) ^ e = (normOneVal p₀ ^ e) ^ e := by
    rw [← pow_mul, ← pow_mul]
    exact sub_eq_zero.mp h0
  have h1 : normOneVal p₁ = normOneVal p₀ :=
    Paley.pow_injective_of_cube hcube (Paley.pow_injective_of_cube hcube hpow)
  rw [h1] at hpp
  simp at hpp
end PeterfalviProblem
