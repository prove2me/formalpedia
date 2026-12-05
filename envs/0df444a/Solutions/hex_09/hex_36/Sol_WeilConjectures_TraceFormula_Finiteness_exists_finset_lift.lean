-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_finset_lift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:19:08.436395+00:00
-- url     : https://prove2.me/submissions/baceb367-39dc-4eb3-becf-cae479b368e1

import Mathlib
import Definitions.hex_c1.hex_49.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_finset_lift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

variable (L : Type) [Field L] (C : Type) [CommRing C] [Algebra L C] [Algebra L[X] C]
  [IsScalarTower L L[X] C]

section Perfect

variable [IsDomain C] [Algebra.Smooth L C] (Lp : Type) [Field Lp] [Algebra L Lp]
  [IsPurelyInseparable L Lp]

end Perfect

section PerfectN

variable [IsDomain C]
  [Algebra.Smooth L C]
  (Lp : Type)
  [Field Lp]
  [Algebra L Lp]
  [IsPurelyInseparable L Lp]
  [PerfectField Lp]

end PerfectN

section Compare

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

/-- One element descends to a subfield -/
theorem _root_.solution (y : integralClosure Lp[X] (BC L C Lp)) :
    ∃ S : Finset Lp, ∀ (E : Type) [Field E] [Algebra L E] [Algebra E Lp] [IsScalarTower L E Lp],
      (S : Set Lp) ⊆ Set.range (algebraMap E Lp) → ∃ z, thetaN L C Lp E z = y := by
  classical
  obtain ⟨P, hPm, hP⟩ := (mem_integralClosure_iff _ _).mp y.2
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset (R := L) (y.1 : Lp ⊗[L] C)
  refine ⟨s.image Prod.fst ∪ P.support.biUnion fun i ↦ (P.coeff i).support.image (P.coeff i).coeff,
    fun E _ _ _ _ hS ↦ ?_⟩
  let pre : Lp → E := fun a ↦
    if h : a ∈ Set.range (algebraMap E Lp) then h.choose else 0
  have hpre : ∀ a ∈ Set.range (algebraMap E Lp), algebraMap E Lp (pre a) = a := fun a ha ↦ by
    simp only [pre, dif_pos ha]
    exact ha.choose_spec
  let z : BC L C E := ∑ i ∈ s, (pre i.1 ⊗ₜ[L] i.2 : E ⊗[L] C)
  have hz : psiBC L C Lp E z = y.1 := by
    rw [hs]
    change (psiBC L C Lp E) (∑ i ∈ s, (pre i.1 ⊗ₜ[L] i.2 : E ⊗[L] C)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [psiBC_tmul, hpre _ (hS (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))]
  have hlift : P ∈ Polynomial.lifts (Polynomial.mapRingHom (algebraMap E Lp)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ∈ P.support
    · have : P.coeff n ∈ Polynomial.lifts (algebraMap E Lp) := by
        rw [Polynomial.lifts_iff_coeff_lifts]
        intro j
        by_cases hj : j ∈ (P.coeff n).support
        · exact hS (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem _ hj⟩))
        · rw [Polynomial.notMem_support_iff.mp hj]
          exact ⟨0, map_zero _⟩
      obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp this
      exact ⟨q, hq⟩
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hPm
  have hzint : IsIntegral E[X] z := by
    refine ⟨Q, hQm, psiBC_injective L C Lp E ?_⟩
    have h1 := Polynomial.hom_eval₂ Q (algebraMap E[X] (BC L C E)) (psiBC L C Lp E).toRingHom z
    rw [psiBC_comp_algebraMap, ← Polynomial.eval₂_map] at h1
    have h2 : (psiBC L C Lp E).toRingHom z = y.1 := hz
    rw [h2, hQ] at h1
    rw [map_zero]
    exact h1.trans hP
  exact ⟨⟨z, hzint⟩, Subtype.ext hz⟩

end Compare

section Main

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

end Main

end WeilConjectures.TraceFormula.Finiteness
end

end
