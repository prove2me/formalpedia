-- Prove2me | solution 1 for GlobalTheory.CompactHarm.weights_of_jointTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:15:39.774698+00:00
-- url     : https://prove2.me/submissions/af77244e-6542-4421-82c2-d1d6b58bf37d

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Theorems.hex_26.hex_1c.Thm_GlobalTheory_CompactHarm_row_degree
import Theorems.hex_7d.hex_c2.Thm_GlobalTheory_CompactHarm_col_degree
import Theorems.hex_1b.hex_7a.Thm_GlobalTheory_CompactHarm_notMem_vars_of_row
import Theorems.hex_70.hex_a1.Thm_GlobalTheory_CompactHarm_colOp_homog
import Theorems.hex_1a.hex_0f.Thm_GlobalTheory_CompactHarm_finite_homog
import Theorems.hex_2e.hex_36.Thm_GlobalTheory_CompactHarm_jointTop_restrict
import Theorems.hex_a6.hex_5c.Thm_GlobalTheory_CompactHarm_mixedWeight_restrict
import Theorems.hex_4e.hex_72.Thm_GlobalTheory_CompactHarm_rows_add_le
import Theorems.hex_84.hex_48.Thm_GlobalTheory_CompactHarm_exists_support_length
import Theorems.hex_36.hex_80.Thm_GlobalTheory_Capelli_mixedOp_lie
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_bf.hex_b7.Thm_GlobalTheory_Capelli_rowOp_eq_colOp
import Theorems.hex_b9.hex_e1.Thm_GlobalTheory_Capelli_rowOp_lie
import Theorems.hex_f5.hex_f5.Thm_GlobalTheory_highest_weight_antitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}
namespace GlobalTheory.CompactHarm
theorem _root_.solution (z : Fin k × Fin m → σ) (hz : Function.Injective z)
    (y : Fin l × Fin m → σ) (hy : Function.Injective y) (hzy : ∀ u w, z u ≠ y w)
    (hs : ∀ s, (∃ u, z u = s) ∨ ∃ w, y w = s) (κ : Fin m → ℂ) (α : Fin k → ℂ) (β : Fin l → ℂ)
    {P : MvPolynomial σ ℂ} (hP : P ≠ 0) (hJ : JointTop z y κ α β P) :
    ∃ (a : Fin k → ℕ) (b : Fin l → ℕ) (p q : ℕ), p + q ≤ m ∧ p ≤ k ∧ q ≤ l ∧
      (∀ c, 0 < a c ↔ (c : ℕ) < p) ∧ (∀ d, 0 < b d ↔ (d : ℕ) < q) ∧
      (κ = fun i => (mixedWeight m a b i : ℂ)) ∧ (α = fun c => (a c : ℂ)) ∧
      (β = fun d => (b d : ℂ)) ∧ P.IsHomogeneous (∑ c, a c + ∑ d, b d) := by
  classical
  obtain ⟨s, hm⟩ := support_nonempty.2 hP
  obtain ⟨a, rfl⟩ : ∃ a : Fin k → ℕ, α = fun c => (a c : ℂ) :=
    ⟨_, funext fun c => (row_degree z (hJ.2.2.2.1 c) hm).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fin l → ℕ, β = fun c => (b c : ℂ) :=
    ⟨_, funext fun c => (row_degree y (hJ.2.2.2.2.2.1 c) hm).symm⟩
  obtain ⟨κ', rfl⟩ : ∃ κ' : Fin m → ℤ, κ = fun c => (κ' c : ℂ) :=
    ⟨_, funext fun c => (col_degree z y (hJ.2.1 c) hm).symm⟩
  have hbij : Function.Bijective (Sum.elim z y) := by
    refine ⟨hz.sumElim hy hzy, fun s => ?_⟩
    rcases hs s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨.inl u, rfl⟩
    · exact ⟨.inr u, rfl⟩
  have : Finite σ := Finite.of_surjective _ hbij.2
  have := Fintype.ofFinite σ
  have hhom : P.IsHomogeneous (∑ c, a c + ∑ d, b d) := by
    intro t ht
    have ht' := mem_support_iff.2 ht
    change Finsupp.weight (fun _ => 1) t = _
    rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, ← hbij.sum_comp,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · exact Finset.sum_congr rfl fun i _ =>
        Nat.cast_injective (R := ℂ) (row_degree z (hJ.2.2.2.1 i) ht')
    · exact Finset.sum_congr rfl fun i _ =>
        Nat.cast_injective (R := ℂ) (row_degree y (hJ.2.2.2.2.2.1 i) ht')
  have := finite_homog (σ := σ) (∑ c, a c + ∑ d, b d)
  have ha : Antitone a := fun i j hij => by
    have := highest_weight_antitone (rowOp ℂ z) (rowOp_lie z hz) (homogeneousSubmodule σ ℂ _)
      (fun i j w hw => by rw [rowOp_eq_colOp]; exact colOp_homog _ _ _ hw) P hhom hP
      (fun c => a c) hJ.2.2.1 (fun c => by simpa using hJ.2.2.2.1 c) hij
    exact Int.ofNat_le.1 this
  have hb : Antitone b := fun i j hij => by
    have := highest_weight_antitone (rowOp ℂ y) (rowOp_lie y hy) (homogeneousSubmodule σ ℂ _)
      (fun i j w hw => by rw [rowOp_eq_colOp]; exact colOp_homog _ _ _ hw) P hhom hP
      (fun c => b c) hJ.2.2.2.2.1 (fun c => by simpa using hJ.2.2.2.2.2.1 c) hij
    exact Int.ofNat_le.1 this
  have hκ : Antitone κ' :=
    highest_weight_antitone (mixedOp ℂ z y) (mixedOp_lie z hz y hy hzy)
      (homogeneousSubmodule σ ℂ _)
      (fun i j w hw => sub_mem (colOp_homog _ _ _ hw) (colOp_homog _ _ _ hw)) P hhom hP
      κ' hJ.1 hJ.2.1
  obtain ⟨p, hp, hpa⟩ := exists_support_length a ha
  obtain ⟨q, hq, hqb⟩ := exists_support_length b hb
  have ha0 : ∀ c : Fin k, p ≤ c → a c = 0 := fun c hc => by have := hpa c; omega
  have hb0 : ∀ c : Fin l, q ≤ c → b c = 0 := fun c hc => by have := hqb c; omega
  have hJ' := (jointTop_restrict hp hq z y _ _ _ (fun c hc => by simp [ha0 c hc])
    (fun c hc => by simp [hb0 c hc]) P
    (fun c i hc => notMem_vars_of_row z (by simpa [ha0 c hc] using hJ.2.2.2.1 c) i)
    (fun c i hc => notMem_vars_of_row y (by simpa [hb0 c hc] using hJ.2.2.2.2.2.1 c) i)).1 hJ
  obtain ⟨h1, h2⟩ := rows_add_le _ (hz.comp ((Fin.castLE_injective hp).prodMap
    Function.injective_id)) _ (hy.comp ((Fin.castLE_injective hq).prodMap
    Function.injective_id)) (fun _ _ => hzy _ _) (fun c => a (Fin.castLE hp c))
    (fun d => b (Fin.castLE hq d)) (fun _ _ h => ha h) (fun _ _ h => hb h)
    (fun c => (hpa _).2 c.2) (fun c => (hqb _).2 c.2) κ' hκ hP hJ'
  rw [mixedWeight_restrict hp hq a b ha0 hb0] at h2
  exact ⟨a, b, p, q, h1, hp, hq, hpa, hqb, by rw [h2], rfl, rfl, hhom⟩
end GlobalTheory.CompactHarm
