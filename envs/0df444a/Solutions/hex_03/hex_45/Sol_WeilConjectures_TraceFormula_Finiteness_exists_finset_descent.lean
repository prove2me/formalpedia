-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_finset_descent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:30.109454+00:00
-- url     : https://prove2.me/submissions/0a54fe9c-289d-41b2-9294-a6887a256c4e

import Mathlib
import Definitions.hex_18.hex_43.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy1
import Definitions.hex_a0.hex_8b.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy2
import Definitions.hex_8e.hex_f9.Def_WeilConjectures_TraceFormula_FinitenessRadGenDescentHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_finset_descent`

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

variable [IsDomain C] [Algebra.Smooth L C] (g : L[X]) (hgu : IsUnit (algebraMap L[X] C g))
  (hgi : ∀ c : C, ∃ n : ℕ, IsIntegral L[X] (algebraMap L[X] C g ^ n * c))
  (Lp : Type) [Field Lp] [Algebra L Lp] [IsPurelyInseparable L Lp] [PerfectField Lp]

end PerfectN

section Compare

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

end Compare

section Main

variable (Lp : Type) [Field Lp] [Algebra L Lp] (E : Type) [Field E] [Algebra L E] [Algebra E Lp]
  [IsScalarTower L E Lp]

end Main

set_option synthInstance.maxHeartbeats 2000000 in

/-- Smoothness and étale boundary descend to a finitely generated subfield -/
theorem _root_.solution [IsDomain C] [Algebra.Smooth L C] (g : L[X])
    (hgu : IsUnit (algebraMap L[X] C g))
    (hgi : ∀ c : C, ∃ n : ℕ, IsIntegral L[X] (algebraMap L[X] C g ^ n * c))
    (Lp : Type) [Field Lp] [Algebra L Lp] [IsPurelyInseparable L Lp] [PerfectField Lp] :
    ∃ S : Finset Lp, ∀ (E : Type) [Field E] [Algebra L E] [Algebra E Lp] [IsScalarTower L E Lp],
      (S : Set Lp) ⊆ Set.range (algebraMap E Lp) →
      Algebra.Smooth E (integralClosure E[X] (BC L C E)) ∧
      Algebra.Etale E (integralClosure E[X] (BC L C E) ⧸
        (Ideal.span {algebraMap E[X] (integralClosure E[X] (BC L C E)) (gE L E g)}).radical) := by
  classical
  have := isDomain_bc L C Lp
  have := finiteType_bc L C Lp
  have hfin : Module.Finite Lp[X] (integralClosure Lp[X] (BC L C Lp)) :=
    finite_integralClosure_of_domain Lp (BC L C Lp)
  have hft : Algebra.FiniteType Lp (integralClosure Lp[X] (BC L C Lp)) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType Lp Lp[X]) inferInstance
  have : IsNoetherianRing (integralClosure Lp[X] (BC L C Lp)) :=
    Algebra.FiniteType.isNoetherianRing Lp _
  obtain ⟨T1, hT1⟩ := hft.out
  set gN := algebraMap Lp[X] (integralClosure Lp[X] (BC L C Lp)) (gE L Lp g) with hgN
  set I := (Ideal.span {gN}).radical
  obtain ⟨T2, hT2⟩ := IsNoetherian.noetherian I
  have hw : ∀ r ∈ T2, ∃ (m : ℕ) (u : integralClosure Lp[X] (BC L C Lp)), u * gN = r ^ m :=
    fun r hr ↦ by
      have hrI : r ∈ I := hT2 ▸ Submodule.subset_span hr
      obtain ⟨m, hm⟩ := hrI
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hm
      exact ⟨m, u, hu⟩
  choose! mR uR huR using hw
  obtain ⟨S, hS⟩ := exists_finset_lift_family L C Lp (T1 ∪ T2 ∪ T2.image uR)
  refine ⟨S, fun E _ _ _ _ hSE ↦ ?_⟩
  have hlift := hS E hSE
  have hrange := range_phiN_eq L C Lp E T1 hT1 fun y hy ↦
    hlift y (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
  let Θ := eqvN L C Lp E hrange
  have : Algebra.Smooth Lp (integralClosure Lp[X] (BC L C Lp)) :=
    smooth_integralClosure_bc L C g hgu hgi Lp
  have : Algebra.Smooth Lp (Lp ⊗[E] integralClosure E[X] (BC L C E)) := Algebra.Smooth.of_equiv Θ.symm
  refine ⟨Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat Lp, ?_⟩
  set IE := (Ideal.span {algebraMap E[X] (integralClosure E[X] (BC L C E)) (gE L E g)}).radical
  have hIE : IE.map (thetaN L C Lp E) = I := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      rintro r ⟨m, hm⟩
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hm
      refine ⟨m, Ideal.mem_span_singleton'.mpr ⟨thetaN L C Lp E u, ?_⟩⟩
      rw [hgN, ← thetaN_algebraMap_gE L C Lp E g, ← map_mul, hu, map_pow]
    · rw [← hT2, Ideal.span_le]
      intro r hr
      have hr : r ∈ T2 := Finset.mem_coe.mp hr
      obtain ⟨r', hr'⟩ := hlift r (Finset.mem_union_left _ (Finset.mem_union_right _ hr))
      obtain ⟨u', hu'⟩ := hlift (uR r) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
      have h : u' * algebraMap E[X] _ (gE L E g) = r' ^ mR r := thetaN_injective L C Lp E (by
        rw [map_mul, map_pow, hu', hr', thetaN_algebraMap_gE]
        exact huR r hr)
      rw [← hr']
      exact Ideal.mem_map_of_mem _ ⟨mR r, Ideal.mem_span_singleton'.mpr ⟨u', h⟩⟩
  have : Algebra.Etale Lp (integralClosure Lp[X] (BC L C Lp) ⧸ I) := etale_quotient_bc L C g hgu Lp
  have hIJ : I = (IE.map (Algebra.TensorProduct.includeRight (R := E) (A := Lp)
      (B := integralClosure E[X] (BC L C E)))).map (Θ : _ →+* _) := by
    change I = (IE.map (Algebra.TensorProduct.includeRight (R := E) (A := Lp)
      (B := integralClosure E[X] (BC L C E))).toRingHom).map (Θ : _ →+* _)
    rw [Ideal.map_map, eqvN_comp_includeRight, hIE]
  let Ψ := (Algebra.TensorProduct.tensorQuotientEquiv Lp (integralClosure E[X] (BC L C E)) Lp
    IE).trans (Ideal.quotientEquivAlg _ I Θ hIJ)
  letI : Module E (integralClosure E[X] (BC L C E) ⧸ IE) := Algebra.toModule
  let e : (integralClosure Lp[X] (BC L C Lp) ⧸ I) ≃ₐ[Lp]
      (Lp ⊗[E] (integralClosure E[X] (BC L C E) ⧸ IE)) := by exact Ψ.symm
  letI : CommRing (integralClosure Lp[X] (BC L C Lp) ⧸ I) := Ideal.Quotient.commRing I
  letI : CommRing (Lp ⊗[E] (integralClosure E[X] (BC L C E) ⧸ IE)) :=
    Algebra.TensorProduct.instCommRing (R := E) (A := Lp) (B := integralClosure E[X] (BC L C E) ⧸ IE)
  have : Algebra.Etale Lp (Lp ⊗[E] (integralClosure E[X] (BC L C E) ⧸ IE)) :=
    Algebra.Etale.of_equiv e
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat Lp

end WeilConjectures.TraceFormula.Finiteness
end

end
