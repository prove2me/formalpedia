-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.IotaMu_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T04:56:43.887797+00:00
-- url     : https://prove2.me/submissions/a3154c11-fb45-4d87-aac1-7b4047efb41d

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_58.hex_a6.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_perm_invariant
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
import Theorems.hex_ab.hex_42.Thm_Formalism_CohomologicalDescent_Symmetrization_card_perms_matching_content_eq_mfact
import Theorems.hex_da.hex_82.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_apply_sum_fiber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R]
theorem cont_surj_aux {ι : Type} {n : ℕ} (m : Sym ι n) : ∃ g : Fin n → ι, cont g = m := by
  obtain ⟨⟨l⟩, hs⟩ := m
  have hl : l.length = n := by simpa using hs
  subst hl
  refine ⟨l.get, ?_⟩
  apply Subtype.ext
  simp [cont, Fin.univ_val_map]

theorem cont_comp_perm_aux {ι : Type} {n : ℕ} (g : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    cont (g ∘ σ) = cont g := by
  apply Subtype.ext
  simp only [cont]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
theorem solution (h2 : AAComm) (h3 : MuEquivariant) (h4 : WordSpec) (h5 : Iteration) : IotaMu := by
  intro k V P R _ _ _ _ _ _ _ _ S n z m
  haveI : IsAddTorsionFree V := by
    refine ⟨fun c hc x y hxy => ?_⟩
    have hc' : (c : k) ≠ 0 := by exact_mod_cast hc
    have : (c : k) • x = (c : k) • y := by simpa [Nat.cast_smul_eq_nsmul] using hxy
    exact smul_right_injective V hc' this
  obtain ⟨g, rfl⟩ := cont_surj_aux m
  have hN0 : (n.factorial : k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  set N : k := (n.factorial : k) with hN
  set Y := AA k S.EW n S.w z with hYdef
  set zb : Tens R P S.W n := N⁻¹ • ∑ σ : Equiv.Perm (Fin n), perm k σ z with hzb
  have hzbinv : ∀ τ : Equiv.Perm (Fin n), perm k τ zb = zb := by
    intro τ
    simp only [zb, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
    rw [← Module.End.mul_apply]
    congr 1
  have hmu : S.mu n zb = S.mu n z := by
    simp only [zb, map_smul, map_sum, symMap_perm_invariant, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hN0, one_smul]
  have hcomm : ∀ σ : Equiv.Perm (Fin n), AA k S.EW n S.w (perm k σ z) = perm k σ Y := by
    intro σ
    have hc := ((h2 k R P S.W S.EW (generators_satisfy_gl_relations S) n σ).2.2 S.w).2
    rw [hYdef, ← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply]
  have hsum : ∑ σ : Equiv.Perm (Fin n), Y (g ∘ σ) = mfact (cont g) • toSym k Y (cont g) := by
    rw [toSym_apply_sum_fiber, Finset.smul_sum]
    calc ∑ σ : Equiv.Perm (Fin n), Y (g ∘ σ)
        = ∑ g' ∈ Finset.univ.filter (fun g' : Fin n → R × P => cont g' = cont g),
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => g ∘ σ = g'), Y (g ∘ σ) :=
          (Finset.sum_fiberwise_of_maps_to (fun σ _ => by simp [cont_comp_perm_aux]) _).symm
      _ = _ := by
        refine Finset.sum_congr rfl (fun g' hg' => ?_)
        rw [Finset.mem_filter] at hg'
        rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
        rw [Finset.sum_const, card_perms_matching_content_eq_mfact g g' hg'.2.symm]
  have hAAzb : AA k S.EW n S.w zb g = N⁻¹ • (mfact (cont g) • toSym k Y (cont g)) := by
    rw [← hsum]
    simp only [zb, map_smul, map_sum, hcomm, Pi.smul_apply, Finset.sum_apply]
    rfl
  have hit := h5 k V P R S n g zb hzbinv
  rw [hmu] at hit
  have hEs : S.Es (cont g) = S.Ew g := (h4 k V P R S n g).2
  show ((mfact (cont g) : k)⁻¹) • S.Es (cont g) (S.mu n z) = _
  rw [hEs, hit, hAAzb]
  have hM0 : (mfact (cont g) : k) ≠ 0 := by
    have : mfact (cont g) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
    exact_mod_cast this
  push_cast
  rw [← Nat.cast_smul_eq_nsmul k (n.factorial), ← Nat.cast_smul_eq_nsmul k (mfact (cont g)),
    smul_smul, smul_smul, smul_smul]
  convert one_smul k _ using 2
  rw [← hN]
  field_simp

