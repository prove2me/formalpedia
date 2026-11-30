-- Prove2me | solution 1 for PeterfalviProblem.false_of_witness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:56:09.182077+00:00
-- url     : https://prove2.me/submissions/cae44ab4-e302-4883-9bc8-6468b52949c0

import Definitions.hex_21.hex_be.Def_PeterfalviProblem_Proof_Exponent
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
import Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame
import Theorems.hex_87.hex_95.Thm_PeterfalviProblem_false_of_ne_three
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_e0.hex_44.Thm_PeterfalviProblem_exists_odd_cube_exponent
import Theorems.hex_b5.hex_42.Thm_PeterfalviProblem_false_of_frobenius_exponent
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_82.hex_68.Thm_PeterfalviProblem_legWeight_false
import Theorems.hex_01.hex_08.Thm_PeterfalviProblem_legWeight_true
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_d1.hex_c0.Thm_PeterfalviProblem_normOneUnits_card
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.legWeight_false
attribute [local simp] PeterfalviProblem.legWeight_true
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) : False := by
  by_cases hq3 : q = 3
  · subst hq3
    obtain ⟨e, he, hcube, hexp⟩ :=
      exists_odd_cube_exponent data hp Nat.prime_three (by decide)
    subst hp
    -- the norm-one units have order `13`, so the exponent is `1`, `3` or `9` mod `13`
    have hncard : Nat.card (normOneUnits 3 3) = 13 := by
      rw [normOneUnits_card 3 3 (by norm_num)]
      norm_num
    have hcubeu : ∀ u : normOneUnits 3 3, u ^ (e * e * e) = u := by
      intro u
      have h := hcube (((u : (GaloisField 3 3)ˣ) : GaloisField 3 3))
      refine Subtype.ext (Units.ext ?_)
      simpa using h
    obtain ⟨u₀, hu₀⟩ := IsCyclic.exists_generator (α := normOneUnits 3 3)
    have hord : orderOf u₀ = 13 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu₀, hncard]
    have hmod : e * e * e ≡ 1 [MOD 13] := by
      have h1 : u₀ ^ (e * e * e) = u₀ ^ 1 := by simpa using hcubeu u₀
      have h2 := pow_eq_pow_iff_modEq.mp h1
      rwa [hord] at h2
    have hdec : ∀ r : ℕ, r < 13 → r * r * r % 13 = 1 → r = 1 ∨ r = 3 ∨ r = 9 := by decide
    have hcases := hdec (e % 13) (Nat.mod_lt _ (by norm_num)) (by
      have hself : e ≡ e % 13 [MOD 13] := (Nat.mod_modEq e 13).symm
      have hmm := ((hself.symm.mul hself.symm).mul hself.symm).trans hmod
      simpa [Nat.ModEq] using hmm)
    have hfrobmk : ∀ jj : ℕ, e % 13 = 3 ^ jj % 13 →
        ∀ u : normOneUnits 3 3, u ^ e = u ^ 3 ^ jj := by
      intro jj hjj u
      have hdvd : orderOf u ∣ 13 := by
        rw [← hncard]
        exact orderOf_dvd_natCard u
      exact pow_eq_pow_iff_modEq.mpr ((show e ≡ 3 ^ jj [MOD 13] from hjj).of_dvd hdvd)
    rcases hcases with h | h | h
    · exact false_of_frobenius_exponent data rfl hexp (hfrobmk 0 (by rw [h]; norm_num))
    · exact false_of_frobenius_exponent data rfl hexp (hfrobmk 1 (by rw [h]; norm_num))
    · exact false_of_frobenius_exponent data rfl hexp (hfrobmk 2 (by rw [h]; norm_num))
  · exact false_of_ne_three data hp hq3
end PeterfalviProblem
