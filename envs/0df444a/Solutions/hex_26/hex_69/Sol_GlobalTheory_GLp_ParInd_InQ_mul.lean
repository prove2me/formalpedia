-- Prove2me | solution 1 for GlobalTheory.GLp.ParInd.InQ.mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:51:35.157674+00:00
-- url     : https://prove2.me/submissions/5c9f1a4a-dbee-4878-9e1b-0dfc3668e57e

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperMulInc
import Definitions.hex_e2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducibleStatement
import Definitions.hex_55.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrincipalCongruenceFixedVectorsIff
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.ParInd
variable {g : ℕ} [Fact g.Prime] {a b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W]
variable {π : Representation ℂ (GL (Fin (a + b)) ℚ_[g]) V} {σ : Representation ℂ (GL (Fin a) ℚ_[g]) W}
  {ν₁ ν₂ : ℚ_[g]ˣ →* ℂˣ} {Λ : V →ₗ[ℂ] W} {χ : (ZMod g)ˣ →* ℂˣ}
theorem solution {p q : Gn g (a + b)} (hp : InQ a p) (hq : InQ a q) : InQ a (p * q) := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  have key : ∀ {r : Gn g (a + b)}, tl a r.val = 1 → ∀ i l : Fin (a + b), (i : ℕ) < a → (l : ℕ) < a →
      r.val i l = if i = l then 1 else 0 := by
    intro r hr i l hi hl
    have := congrFun (congrFun hr ⟨i, hi⟩) ⟨l, hl⟩
    simp only [tl, Formalism.MainNotions.ArithmeticCylinders.entN, Matrix.one_apply] at this
    rw [dif_pos ⟨i.isLt, l.isLt⟩] at this
    simpa [Fin.ext_iff] using this
  have tp := key hp2
  have tq := key hq2
  refine ⟨?_, ?_⟩
  · intro i j hj hi
    rw [Units.val_mul, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : (l : ℕ) < a
    · rw [hp1 i l hl hi, zero_mul]
    · rw [hq1 l j hj (not_lt.1 hl), mul_zero]
  · ext i j
    have hI : (i : ℕ) < a + b := by omega
    have hJ : (j : ℕ) < a + b := by omega
    show Formalism.MainNotions.ArithmeticCylinders.entN (p * q).val i j = _
    unfold Formalism.MainNotions.ArithmeticCylinders.entN
    rw [dif_pos ⟨hI, hJ⟩, Units.val_mul, Matrix.mul_apply,
      Finset.sum_eq_single (⟨i, hI⟩ : Fin (a + b))]
    · rw [tp _ _ i.isLt i.isLt, if_pos rfl, one_mul, tq _ _ i.isLt j.isLt]
      simp [Matrix.one_apply, Fin.ext_iff]
    · intro l _ hl
      by_cases hla : (l : ℕ) < a
      · rw [tp _ _ i.isLt hla, if_neg (Ne.symm hl), zero_mul]
      · rw [hq1 l _ j.isLt (not_lt.1 hla), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
