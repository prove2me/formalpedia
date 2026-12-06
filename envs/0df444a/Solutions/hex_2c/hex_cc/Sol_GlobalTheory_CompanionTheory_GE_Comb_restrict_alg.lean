-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Comb.restrict_alg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:18:16.326202+00:00
-- url     : https://prove2.me/submissions/b446b090-aa2b-4c0e-8c42-8d1ecbf35330

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Theorems.hex_e0.hex_c7.Thm_GlobalTheory_CompanionTheory_GE_Comb_closedSys_restrict
import Theorems.hex_8f.hex_d8.Thm_GlobalTheory_CompanionTheory_GE_Comb_map_pow_le
import Theorems.hex_8b.hex_96.Thm_GlobalTheory_CompanionTheory_GE_Comb_map_restrict
import Theorems.hex_00.hex_70.Thm_GlobalTheory_CompanionTheory_GE_Comb_powSub_anti
import Theorems.hex_3f.hex_f3.Thm_GlobalTheory_CompanionTheory_GE_Comb_propSupp_restrict
import Theorems.hex_60.hex_e0.Thm_GlobalTheory_CompanionTheory_GE_Comb_qc_map
import Theorems.hex_bc.hex_4e.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_eq_univ_of_supportedIn
import Theorems.hex_82.hex_76.Thm_GlobalTheory_CompanionTheory_GE_Comb_supportedIn_of_secs_eq_univ
import Theorems.hex_a6.hex_16.Thm_GlobalTheory_CompanionTheory_GE_Comb_sys_anti
import Theorems.hex_0e.hex_c6.Thm_GlobalTheory_CompanionTheory_GE_Comb_sys_iter
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_CompanionTheory_GE_Comb_sys_le
import Theorems.hex_d0.hex_73.Thm_GlobalTheory_CompanionTheory_GE_secs_map_arrow
import Theorems.hex_52.hex_12.Thm_GlobalTheory_T_artin_rees_subobject
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_T_proper_inf_ideal_sheaves
import Theorems.hex_d6.hex_b6.Thm_P2M_GlobalTheory_CompanionTheory_GE_Comb_map_sup__a0755a84a7e8
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [X.Over (Spec (.of A))]
variable {I} {S : ℕ → Subobject E}
variable {D : Subobject E}
lemma alg_of (hS : ClosedSys I E S) (hE : E.IsQuasicoherent) (hD : QC D)
    {c k : ℕ} (hc : ∀ e, S (e + c) ≤ D ⊔ powSub I E (e + 1))
    (hprop : ∀ T₁ T₂ : X.IdealSheafData, IsProper (T₁.subschemeι ≫ (X ↘ Spec (.of A))) →
      IsProper (T₂.subschemeι ≫ (X ↘ Spec (.of A))) →
      IsProper ((T₁ ⊓ T₂).subschemeι ≫ (X ↘ Spec (.of A))))
    (halg : Alg I (D : X.Modules) (restrictSys I D S k)) (hPD : PropSupp A D) : Alg I E S := by
  obtain ⟨B', hB'q, hB'P, hB'⟩ := halg
  refine ⟨(Subobject.map D.arrow).obj B', qc_map hB'q, ?_, fun e => ?_⟩
  · obtain ⟨T₁, h1, s1⟩ := hPD
    obtain ⟨T₂, h2, s2⟩ := hB'P
    refine ⟨T₁ ⊓ T₂, hprop T₁ T₂ h1 h2, supportedIn_of_secs_eq_univ hE (qc_map hB'q) fun U hU hd => ?_⟩
    have d1 : Disjoint (U : Set X) (T₁.support : Set X) :=
      hd.mono_right (Scheme.IdealSheafData.support_antitone inf_le_left)
    have d2 : Disjoint (U : Set X) (T₂.support : Set X) :=
      hd.mono_right (Scheme.IdealSheafData.support_antitone inf_le_right)
    have e1 := secs_eq_univ_of_supportedIn hE hD s1 hU d1
    have e2 := secs_eq_univ_of_supportedIn hD hB'q s2 hU d2
    rw [GlobalTheory.CompanionTheory.GE.secs_map_arrow, e2, Set.image_univ]
    exact e1
  · have hmap : (Subobject.map D.arrow).obj B' ⊔
        (Subobject.map D.arrow).obj (powSub I (D : X.Modules) (e + 1)) =
        (D ⊓ S (e + k)) ⊔ (Subobject.map D.arrow).obj (powSub I (D : X.Modules) (e + 1)) := by
      rw [← map_sup', hB' e, map_restrict]
    have hQ := map_pow_le I hE hD (e + 1)
    apply le_antisymm
    · refine sup_le ?_ (hS.pow_le e)
      refine le_sup_left.trans (hmap.le.trans (sup_le ?_ (hQ.trans (hS.pow_le e))))
      exact inf_le_right.trans (sys_anti hS (by omega))
    · refine (sys_iter hS e (k + c)).trans (sup_le ?_ le_sup_right)
      rw [← add_assoc]
      refine (sys_le hS hE hD hc (e + k)).trans (sup_le ?_ ?_)
      · refine (le_sup_left.trans hmap.ge).trans (sup_le le_sup_left (hQ.trans le_sup_right))
      · exact (powSub_anti I E (by omega)).trans le_sup_right
end
end GlobalTheory.CompanionTheory.GE.Comb
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Comb
theorem solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsSeparated (X ↘ Spec (.of A))] [LocallyOfFiniteType (X ↘ Spec (.of A))] [QuasiCompact (X ↘ Spec (.of A))] {E : X.Modules}, IsCoherent E → ∀ {S : ℕ → Subobject E}, ClosedSys I E S → PropSupp A (S 0) → ∀ (D : Subobject E), (D : X.Modules).IsQuasicoherent → ∀ c : ℕ, (∀ e, S (e + c) ≤ D ⊔ powSub I E (e + 1)) → ∃ c' : ℕ, ClosedSys I (D : X.Modules) (restrictSys I D S c') ∧ PropSupp A (restrictSys I D S c' 0) ∧ (Alg I (D : X.Modules) (restrictSys I D S c') → PropSupp A D → Alg I E S) := by
  intro A _ _ I X _ _ _ _ E hE S hS hP D hD c hc
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of A))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of A))
  obtain ⟨k, ar⟩ := GlobalTheory.T.artin_rees_subobject I hE D hD
  exact ⟨k, closedSys_restrict hS hE.1 hD hc ar, propSupp_restrict hS hE.1 hD hP k,
    fun halg hPD => alg_of hS hE.1 hD hc (fun T₁ T₂ => GlobalTheory.T.proper_inf_ideal_sheaves _ T₁ T₂) halg hPD⟩
