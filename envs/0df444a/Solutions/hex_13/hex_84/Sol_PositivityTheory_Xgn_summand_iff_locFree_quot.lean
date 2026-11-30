-- Prove2me | solution 1 for PositivityTheory.Xgn.summand_iff_locFree_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:04:50.885404+00:00
-- url     : https://prove2.me/submissions/d3a5bbd2-960b-47bb-9058-8ef239b2c071

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Theorems.hex_a8.hex_87.Thm_PositivityTheory_Xgn_A_summand_of_quot_exists_dual
import Theorems.hex_c8.hex_46.Thm_PositivityTheory_Xgn_A_summand_of_quot_locFree_of_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory.Xgn.A_summand_of_quot
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {V : Type} [AddCommGroup V] [Module Ω V] (U : Submodule Ω V) (N m : ℕ) (L : AddSubgroup V), LocFree R N L → (LocFree R m (L.map U.mkQ.toAddMonoidHom) → Summand L U) ∧ (Summand L U → LocFree R (Module.finrank Ω U) (L.comap U.subtype.toAddMonoidHom) ∧ LocFree R (N - Module.finrank Ω U) (L.map U.mkQ.toAddMonoidHom)) := by
  intro o Ω _ _ _ R V _ _ U N m L hN
  have hst : ∀ a ∈ R, ∀ e ∈ L, a • e ∈ L := hN.1
  constructor
  · intro hm
    obtain ⟨-, k, φ, v, hv, hφ, hsum⟩ := PositivityTheory.Xgn.A_summand_of_quot.exists_dual R hm
    have hlift : ∀ i, ∃ e ∈ L, U.mkQ e = v i := fun i => by
      obtain ⟨e, he, hev⟩ := AddSubgroup.mem_map.1 (hv i)
      exact ⟨e, he, hev⟩
    choose w hw hwv using hlift
    have hkey : ∀ x : V ⧸ U, U.mkQ (∑ i, φ i x • w i) = x := by
      intro x
      rw [map_sum]
      simp only [map_smul, hwv]
      exact hsum x
    refine ⟨LinearMap.id - (∑ i, LinearMap.smulRight (φ i) (w i)) ∘ₗ U.mkQ, ?_, ?_, ?_⟩
    · intro x
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smulRight_apply, map_sub, hkey, sub_self]
    · intro u hu
      have h0 : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).2 hu
      simp [h0]
    · intro e he
      have hme : U.mkQ e ∈ AddSubgroup.map U.mkQ.toAddMonoidHom L := AddSubgroup.mem_map_of_mem _ he
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smulRight_apply]
      exact sub_mem he (AddSubgroup.sum_mem _ fun i _ => hst _ (hφ i _ hme) _ (hw i))
  · rintro ⟨ρ, hρU, hρid, hρL⟩
    obtain ⟨hrank, k, φ, v, hv, hφ, hsum⟩ := PositivityTheory.Xgn.A_summand_of_quot.exists_dual R hN
    have hfin : Module.Finite Ω V := by
      refine Module.Finite.of_surjective (∑ i, LinearMap.smulRight (LinearMap.proj i : (Fin k × Fin N → Ω) →ₗ[Ω] Ω) (v i)) ?_
      intro e
      refine ⟨fun i => φ i e, ?_⟩
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
      exact hsum e
    constructor
    · refine PositivityTheory.Xgn.A_summand_of_quot.locFree_of_dual R (fun a ha e he => hst a ha _ he) rfl
        (fun i => (φ i).comp U.subtype) (fun i => ⟨ρ (v i), hρU _⟩) (fun i => hρL _ (hv i))
        (fun i e he => hφ i _ he) ?_
      intro e
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.comp_apply, Submodule.subtype_apply]
      calc ∑ i, φ i e • ρ (v i) = ρ (∑ i, φ i e • v i) := by simp [map_sum, map_smul]
        _ = e := by rw [hsum]; exact hρid _ e.2
    · have hker : ∀ i, U ≤ LinearMap.ker ((φ i).comp (LinearMap.id - ρ)) := by
        intro i u hu
        simp [LinearMap.mem_ker, hρid u hu]
      refine PositivityTheory.Xgn.A_summand_of_quot.locFree_of_dual R ?_ ?_
        (fun i => U.liftQ ((φ i).comp (LinearMap.id - ρ)) (hker i)) (fun i => U.mkQ (v i))
        (fun i => AddSubgroup.mem_map_of_mem _ (hv i)) ?_ ?_
      · intro a ha x hx
        obtain ⟨e, he, rfl⟩ := AddSubgroup.mem_map.1 hx
        refine AddSubgroup.mem_map.2 ⟨a • e, hst a ha e he, ?_⟩
        simp
      · rw [← hrank, ← Submodule.finrank_quotient_add_finrank U]
        omega
      · intro i x hx
        obtain ⟨e, he, rfl⟩ := AddSubgroup.mem_map.1 hx
        simp only [LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.liftQ_apply,
          LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
        exact hφ i _ (sub_mem he (hρL e he))
      · intro x
        obtain ⟨e, rfl⟩ := U.mkQ_surjective x
        simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply]
        have h1 : ∑ i, φ i (e - ρ e) • (Submodule.Quotient.mk (v i) : V ⧸ U) =
            U.mkQ (∑ i, φ i (e - ρ e) • v i) := by
          simp [map_sum, map_smul]
        rw [h1, hsum, map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero U).2 (hρU e), sub_zero]
end PositivityTheory.Xgn
