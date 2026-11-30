-- Prove2me | solution 1 for PeterfalviProblem.false_of_odd_cube_exponent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:41:26.310798+00:00
-- url     : https://prove2.me/submissions/d4e22492-20f5-4756-aef7-1b19618fdad2

import Definitions.hex_21.hex_be.Def_PeterfalviProblem_Proof_Exponent
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
import Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame
import Theorems.hex_5c.hex_70.Thm_PeterfalviProblem_false_of_masterFormula_delta_zero
import Theorems.hex_85.hex_15.Thm_PeterfalviProblem_false_of_masterFormula_sigma_zero
import Theorems.hex_9b.hex_5f.Thm_PeterfalviProblem_false_of_masterFormula_mu_ne_zero
import Theorems.hex_b7.hex_e4.Thm_PeterfalviProblem_false_of_masterFormula_cubic
import Theorems.hex_7c.hex_74.Thm_PeterfalviProblem_Paley_card_paleySet_lower
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_8d.hex_d6.Thm_PeterfalviProblem_exists_collisionPair_of_sub_ne_zero
import Theorems.hex_c8.hex_68.Thm_PeterfalviProblem_exists_masterFormula_of_no_collision
import Theorems.hex_4f.hex_25.Thm_PeterfalviProblem_false_of_collisionPair
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_82.hex_68.Thm_PeterfalviProblem_legWeight_false
import Theorems.hex_01.hex_08.Thm_PeterfalviProblem_legWeight_true
import Theorems.hex_32.hex_03.Thm_PeterfalviProblem_mem_normOneUnits_iff_isSquare
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
import Theorems.hex_8a.hex_65.Thm_PeterfalviProblem_not_isSquare_neg_one_galois
import Theorems.hex_db.hex_8c.Thm_PeterfalviProblem_skewPair_edge_left_ne_zero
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
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data) : False := by
  subst hp
  classical
  have hq0 : q ≠ 0 := hqprime.ne_zero
  have hneg1 := not_isSquare_neg_one_galois rfl hq0 hqodd
  -- four distinct points of the Paley set
  let : Fintype (GaloisField 3 q) := Fintype.ofFinite _
  have : CharP (GaloisField 3 q) 3 := by
    rw [← Algebra.charP_iff (ZMod 3) (GaloisField 3 q) 3]
    exact ZMod.charP 3
  have h30 : (3 : GaloisField 3 q) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (GaloisField 3 q) 3
  set T : Finset (GaloisField 3 q) := {a ∈ Finset.univ | a ∈ Paley.paleySet (GaloisField 3 q)}
    with hTdef
  have hT : ∀ a, a ∈ T ↔ a ∈ Paley.paleySet (GaloisField 3 q) := by
    intro a
    simp [hTdef]
  have hlow := Paley.card_paleySet_lower h30 hneg1 T hT
  have hcard : Fintype.card (GaloisField 3 q) = 3 ^ q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 q hq0
  have hq5 : 5 ≤ q := by
    have h2 := hqprime.two_le
    have hodd := Nat.odd_iff.mp hqodd
    omega
  have hcard5 : 3 ^ 5 ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) hq5
  have hT4 : 4 ≤ T.card := by
    rw [hcard] at hlow
    omega
  obtain ⟨t₁, ht₁⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨t₂, ht₂⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem ht₁]; omega : 0 < (T.erase t₁).card)
  obtain ⟨t₃, ht₃⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem ht₂, Finset.card_erase_of_mem ht₁]; omega :
      0 < ((T.erase t₁).erase t₂).card)
  obtain ⟨t₄, ht₄⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem ht₃, Finset.card_erase_of_mem ht₂,
        Finset.card_erase_of_mem ht₁]; omega :
      0 < (((T.erase t₁).erase t₂).erase t₃).card)
  have h12 : t₂ ≠ t₁ := Finset.ne_of_mem_erase ht₂
  have h23 : t₃ ≠ t₂ := Finset.ne_of_mem_erase ht₃
  have h13 : t₃ ≠ t₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht₃)
  have h34 : t₄ ≠ t₃ := Finset.ne_of_mem_erase ht₄
  have h24 : t₄ ≠ t₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht₄)
  have h14 : t₄ ≠ t₁ :=
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht₄))
  obtain ⟨hp₁0, hp₁sq, hp₁10, hp₁1sq⟩ := (hT t₁).mp ht₁
  obtain ⟨hp₂0, hp₂sq, hp₂10, hp₂1sq⟩ := (hT t₂).mp (Finset.mem_of_mem_erase ht₂)
  obtain ⟨hp₃0, hp₃sq, hp₃10, hp₃1sq⟩ :=
    (hT t₃).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht₃))
  obtain ⟨hp₄0, hp₄sq, hp₄10, hp₄1sq⟩ := (hT t₄).mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht₄)))
  -- the corresponding Paley points
  let mk : ∀ (t : GaloisField 3 q), t ≠ 0 → IsSquare t → normOneUnits 3 q :=
    fun t ht0 htsq => ⟨Units.mk0 t ht0,
      (mem_normOneUnits_iff_isSquare rfl hq0 _).mpr (by simpa using htsq)⟩
  have hxx₁ : normOneVal (mk (t₁ + 1) hp₁10 hp₁1sq) = normOneVal (mk t₁ hp₁0 hp₁sq) + 1 := rfl
  have hxx₂ : normOneVal (mk (t₂ + 1) hp₂10 hp₂1sq) = normOneVal (mk t₂ hp₂0 hp₂sq) + 1 := rfl
  have hxx₃ : normOneVal (mk (t₃ + 1) hp₃10 hp₃1sq) = normOneVal (mk t₃ hp₃0 hp₃sq) + 1 := rfl
  have hxx₄ : normOneVal (mk (t₄ + 1) hp₄10 hp₄1sq) = normOneVal (mk t₄ hp₄0 hp₄sq) + 1 := rfl
  have hne₁₂ : normOneVal (mk (t₁ + 1) hp₁10 hp₁1sq)
      ≠ normOneVal (mk (t₂ + 1) hp₂10 hp₂1sq) :=
    fun h => h12.symm (by
      have h' : (t₁ + 1 : GaloisField 3 q) = t₂ + 1 := h
      linear_combination h')
  have hne₁₃ : normOneVal (mk (t₁ + 1) hp₁10 hp₁1sq)
      ≠ normOneVal (mk (t₃ + 1) hp₃10 hp₃1sq) :=
    fun h => h13.symm (by
      have h' : (t₁ + 1 : GaloisField 3 q) = t₃ + 1 := h
      linear_combination h')
  have hne₁₄ : normOneVal (mk (t₁ + 1) hp₁10 hp₁1sq)
      ≠ normOneVal (mk (t₄ + 1) hp₄10 hp₄1sq) :=
    fun h => h14.symm (by
      have h' : (t₁ + 1 : GaloisField 3 q) = t₄ + 1 := h
      linear_combination h')
  have hne₂₃ : normOneVal (mk (t₂ + 1) hp₂10 hp₂1sq)
      ≠ normOneVal (mk (t₃ + 1) hp₃10 hp₃1sq) :=
    fun h => h23.symm (by
      have h' : (t₂ + 1 : GaloisField 3 q) = t₃ + 1 := h
      linear_combination h')
  have hne₂₄ : normOneVal (mk (t₂ + 1) hp₂10 hp₂1sq)
      ≠ normOneVal (mk (t₄ + 1) hp₄10 hp₄1sq) :=
    fun h => h24.symm (by
      have h' : (t₂ + 1 : GaloisField 3 q) = t₄ + 1 := h
      linear_combination h')
  have hne₃₄ : normOneVal (mk (t₃ + 1) hp₃10 hp₃1sq)
      ≠ normOneVal (mk (t₄ + 1) hp₄10 hp₄1sq) :=
    fun h => h34.symm (by
      have h' : (t₃ + 1 : GaloisField 3 q) = t₄ + 1 := h
      linear_combination h')
  -- a collision is impossible
  by_cases hcoll : ∃ p₀ p₁ r₀ r₁ : normOneUnits 3 q,
      normOneVal p₀ = normOneVal p₁ + 1 ∧ normOneVal r₀ = normOneVal r₁ + 1 ∧
      normOneVal p₀ ≠ normOneVal r₀ ∧
      normOneVal r₀ ^ e - normOneVal p₀ ^ e = normOneVal r₁ ^ e - normOneVal p₁ ^ e
  · obtain ⟨p₀, p₁, r₀, r₁, hpp, hrr, hne, heq⟩ := hcoll
    obtain ⟨S, S', hpair⟩ := exists_collisionPair_of_sub_ne_zero rfl hq0 hqodd p₀ p₁ r₀ r₁
      hpp hrr (by linear_combination -heq) (skewPair_edge_left_ne_zero hcube hne)
    exact false_of_collisionPair data rfl hqprime hq3 hqodd he hcube hexp hpair
  push Not at hcoll
  -- without collisions, the master formula holds
  obtain ⟨lamP, lamM, hmaster⟩ := exists_masterFormula_of_no_collision data rfl hqprime hq3
    hqodd he hcube hexp hxx₁ hxx₂ hxx₃ hne₁₂ hne₁₃ hne₂₃ hcoll
  by_cases hDel : lamP = lamM
  · rw [hDel] at hmaster
    exact false_of_masterFormula_delta_zero rfl he hcube hxx₁ hxx₂ hxx₃
      hne₁₂ hne₁₃ hne₂₃ hmaster
  by_cases hSig : lamP + lamM = 0
  · have hlamM : lamM = -lamP := by linear_combination hSig
    rw [hlamM] at hmaster
    exact false_of_masterFormula_sigma_zero data rfl hqprime hq3 hqodd he hcube hexp
      hxx₁ hxx₂ hne₁₂ hmaster
  by_cases hmu : lamP - lamP ^ (3 : ℕ) = 0 ∧ lamM - lamM ^ (3 : ℕ) = 0
  · exact false_of_masterFormula_cubic rfl hq0 hqodd he hcube hxx₁ hxx₂ hxx₃ hxx₄
      hne₁₂ hne₁₃ hne₁₄ hne₂₃ hne₂₄ hne₃₄ hmaster hmu.1 hmu.2 hDel hSig
  · exact false_of_masterFormula_mu_ne_zero rfl hq0 hqodd he hcube hxx₁ hxx₂ hxx₃
      hne₁₂ hne₁₃ hne₂₃ hcoll hmaster hSig hmu
end PeterfalviProblem
