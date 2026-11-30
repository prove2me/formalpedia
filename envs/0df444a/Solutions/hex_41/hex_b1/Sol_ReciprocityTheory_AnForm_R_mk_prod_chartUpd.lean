-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.mk_prod_chartUpd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:07:59.922627+00:00
-- url     : https://prove2.me/submissions/cbef6e96-334f-4418-97d4-88c5c5dd13e6

import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Theorems.hex_2a.hex_12.Thm_ReciprocityTheory_AnForm_R_prod_X_chartUpd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution {P : Ideal (MvPolynomial (Σ k, ι k) ℂ)} (p p' : (k : K) → ι k) :
    Ideal.Quotient.mk (segreIdeal P) (∏ k, X (chartUpd p ⟨k, p' k⟩)) =
      Ideal.Quotient.mk (segreIdeal P) (X p' * X p ^ (Fintype.card K - 1)) := by
  classical
  let x : K → MvPolynomial (Σ k, ι k) ℂ := fun j => X ⟨j, p j⟩
  let c : K → MvPolynomial (Σ k, ι k) ℂ := fun k => ∏ j ∈ Finset.univ.erase k, x j
  have hseg : ∀ v : (k : K) → ι k, segreMap (X v : MvPolynomial ((k : K) → ι k) ℂ) =
      ∏ k, (X ⟨k, v k⟩ : MvPolynomial (Σ k, ι k) ℂ) := fun v => by
    simp [segreMap]
  have hne : (∏ j, x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => X_ne_zero _
  have hn : Fintype.card K - 1 + 1 = Fintype.card K := Nat.sub_add_cancel Fintype.card_pos

  have hcprod : (∏ k, c k) = (∏ j, x j) ^ (Fintype.card K - 1) := by
    apply mul_right_cancel₀ hne
    rw [← pow_succ, hn, ← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl fun k _ => Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
    rw [Finset.prod_const, Finset.card_univ]
  rw [Ideal.Quotient.eq, segreIdeal, Ideal.mem_comap, map_sub]
  have h1 : segreMap (∏ k, X (chartUpd p ⟨k, p' k⟩) : MvPolynomial ((k : K) → ι k) ℂ) =
      (∏ k, c k) * ∏ k, (X ⟨k, p' k⟩ : MvPolynomial (Σ k, ι k) ℂ) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hseg]
    exact prod_X_chartUpd p ⟨k, p' k⟩
  have h2 : segreMap (X p' * X p ^ (Fintype.card K - 1) : MvPolynomial ((k : K) → ι k) ℂ) =
      (∏ k, (X ⟨k, p' k⟩ : MvPolynomial (Σ k, ι k) ℂ)) * (∏ j, x j) ^ (Fintype.card K - 1) := by
    rw [map_mul, map_pow, hseg, hseg]
  rw [h1, h2, hcprod, mul_comm, sub_self]
  exact P.zero_mem
end ReciprocityTheory.AnForm.R
