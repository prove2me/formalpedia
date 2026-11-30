-- Prove2me | solution 1 for UpperTheory.V.vvle_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:24:57.186586+00:00
-- url     : https://prove2.me/submissions/74312e04-8115-4de0-9dc2-afedb70eb58f

import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_80.hex_ef.Def_Development_AutomorphicArithmetic_CharacterBoxes_ExistsPageN
import Definitions.hex_8e.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LengthEqAddEigen
import Theorems.hex_0d.hex_fa.Thm_UpperTheory_V_shaLen_eq_add
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.Top
open UpperTheory UpperTheory.V
namespace UpperTheory.V
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {t : ℕ} {B₂ Bm Bp : ℝ}
    (h2 : BoundedHeightTwoPlaceCondition E t B₂) (hm : VVminusLe E t Bm) (hp : VVplusLe E t Bp) : VVle E t (B₂ * Real.log 2 + Bm + Bp) := by
  intro Ω _ _ _ ld
  have h2' := h2 Ω (ld 2)
  have hm' := hm Ω ld
  have hp' := hp Ω ld
  refine ⟨?_, ?_⟩
  · intro p _ e he1 he2
    by_cases hp2 : p = 2
    · subst hp2
      exact h2'.1 e he1 he2
    · rw [shaLen_eq_add hp2 (ld p) e]
      exact WithTop.add_ne_top.mpr ⟨hp'.1 p e hp2 he1 he2, hm'.1 p e hp2 he1 he2⟩
  · intro S
    set g : Nat.Primes → ℝ := fun l => Real.log (l : ℕ) *
      ∑ e ∈ Finset.Ico 1 t,
        ((@shaLen E Ω _ _ _ _ _ l ⟨l.2⟩ (@ld l ⟨l.2⟩) (e : ℤ)).toNat : ℝ) with hg
    show ∑ l ∈ S, g l ≤ _
    have hnn : ∀ l : Nat.Primes, 0 ≤ g l := fun l =>
      mul_nonneg (Real.log_nonneg (by exact_mod_cast l.2.one_lt.le))
        (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun l : Nat.Primes => (l : ℕ) = 2)]
    let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
    have hA : ∑ l ∈ S.filter (fun l : Nat.Primes => (l : ℕ) = 2), g l ≤ B₂ * Real.log 2 := by
      calc ∑ l ∈ S.filter (fun l : Nat.Primes => (l : ℕ) = 2), g l
          ≤ ∑ l ∈ ({p2} : Finset Nat.Primes), g l := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro l hl
              simp only [Finset.mem_filter] at hl
              simp only [Finset.mem_singleton]
              exact Subtype.ext hl.2
            · intro l _ _
              exact hnn l
        _ = g p2 := Finset.sum_singleton g p2
        _ = Real.log 2 * ∑ e ∈ Finset.Ico 1 t, ((shaLen (ld 2) (e : ℤ)).toNat : ℝ) := by
            simp only [hg, p2]
            norm_num
        _ ≤ Real.log 2 * B₂ := mul_le_mul_of_nonneg_left h2'.2 (Real.log_nonneg (by norm_num))
        _ = B₂ * Real.log 2 := mul_comm _ _
    have hB : ∑ l ∈ S.filter (fun l : Nat.Primes => ¬ (l : ℕ) = 2), g l ≤ Bm + Bp := by
      have hS : ∀ l ∈ S.filter (fun l : Nat.Primes => ¬ (l : ℕ) = 2), (l : ℕ) ≠ 2 :=
        fun l hl => (Finset.mem_filter.mp hl).2
      have e1 := hm'.2 _ hS
      have e2 := hp'.2 _ hS
      have heq : ∑ l ∈ S.filter (fun l : Nat.Primes => ¬ (l : ℕ) = 2), g l =
          (∑ l ∈ S.filter (fun l : Nat.Primes => ¬ (l : ℕ) = 2), Real.log (l : ℕ) *
            ∑ e ∈ Finset.Ico 1 t, ((@minusLen E Ω _ _ _ _ _ _ l ⟨l.2⟩ (@ld l ⟨l.2⟩) e).toNat : ℝ)) +
          (∑ l ∈ S.filter (fun l : Nat.Primes => ¬ (l : ℕ) = 2), Real.log (l : ℕ) *
            ∑ e ∈ Finset.Ico 1 t, ((@plusLen E Ω _ _ _ _ _ _ l ⟨l.2⟩ (@ld l ⟨l.2⟩) e).toNat : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        simp only [hg]
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun e he => ?_
        haveI : Fact (l : ℕ).Prime := ⟨l.2⟩
        have hl2 := (Finset.mem_filter.mp hl).2
        obtain ⟨he1, he2⟩ := Finset.mem_Ico.mp he
        rw [shaLen_eq_add hl2 (ld l) e, ENat.toNat_add (hp'.1 l e hl2 he1 he2) (hm'.1 l e hl2 he1 he2),
          Nat.cast_add, add_comm]
      rw [heq]
      linarith
    linarith
end UpperTheory.V
