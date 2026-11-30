-- Prove2me | solution 1 for GlobalTheory.Jet.Germ.jets_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:45:46.467598+00:00
-- url     : https://prove2.me/submissions/786ffb9b-019a-4adc-9bbf-2b2018a3b5a3

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraicStatement
import Definitions.hex_fc.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBound
import Theorems.hex_b9.hex_53.Thm_GlobalTheory_Jet_Germ_shift_apply
import Theorems.hex_7b.hex_a3.Thm_GlobalTheory_Jet_Germ_shift_gl
import Theorems.hex_4e.hex_f3.Thm_GlobalTheory_Jet_Germ_ew_shift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_60.hex_27.Thm_Formalism_REAL_compactSpan_isCompactInvariant
import Theorems.hex_60.hex_68.Thm_Formalism_REAL_compact_span_stable
import Theorems.hex_0d.hex_8d.Thm_GlobalTheory_T_jet_uniqueness_algebraic
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Germ
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
namespace GlobalTheory.Jet.Germ
theorem _root_.solution {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ V} {lam : Fin n → ℝ} {g : ℝ} {u : V}
    (h1 : GlRel E) (h2 : IsUnitary ε E) (h3 : KHighest ε E (LamOf ε lam) u)
    (h4 : FiniteDimensional ℂ (kSpan ε E u)) (h5 : ∀ a b : Fin n, a < b → ε a ≠ ε b → g ≤ lam a - lam b)
    (h6 : 2 * (n : ℝ) < g) (J : kSpan ε E u →ₗ[ℂ] (List (Fin n × Fin n) → V)) (hmem : ∀ x, J x ∈ jets ε E u)
    (hr : ∀ c d (h : ε c = ε d) (x : kSpan ε E u) w,
      J ⟨E c d x, compact_span_stable u c d h x x.2⟩ w = J x (w ++ [(c, d)]))
    (hm : ∀ G (hG : G ∈ Vminus ε E (LamOf ε lam) u) w,
      ∑ a, ∑ b, J ⟨at1 G a b, vminus_mem hG a b⟩ (w ++ [(a, b)]) = 0)
    (h0 : ∀ x, J x [] = 0) : ∀ x w, J x w = 0 := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (kSpan ε E u).subtype (Submodule.ker_subtype _)
  have hp' : ∀ (x : V) (hx : x ∈ kSpan ε E u), p x = ⟨x, hx⟩ := fun x hx => LinearMap.congr_fun hp ⟨x, hx⟩
  let ι : V →ₗ[ℂ] jets ε E u := (LinearMap.codRestrict (jets ε E u) J hmem) ∘ₗ p
  let ev : jets ε E u →ₗ[ℂ] V :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : List (Fin n × Fin n) => V) []) ∘ₗ (jets ε E u).subtype
  have hι : ∀ (x : V) (hx : x ∈ kSpan ε E u) w, (ι x).1 w = J ⟨x, hx⟩ w := by
    intro x hx w
    simp only [ι, LinearMap.comp_apply, hp' x hx, LinearMap.codRestrict_apply]
  have hev : ∀ y : jets ε E u, ev y = y.1 [] := fun y => rfl
  have key := GlobalTheory.T.jet_uniqueness_algebraic V n ε E lam g u h1 h2 h3 h4 h5 h6 (jets ε E u) (shift ε E u) ι ev (shift_gl ε E u)
    (by
      intro c d h x hx
      apply Subtype.ext; funext w
      rw [shift_apply, hι x hx, hι _ (compactSpan_isCompactInvariant ε E u c d h x hx)]
      exact hr c d h ⟨x, hx⟩ w)
    (fun y => y.2.1 [])
    (by
      intro c d h y
      rw [hev, hev, shift_apply]
      exact y.2.2.1 [] c d h)
    (by
      intro G hG
      have hι' : ∀ a b w, (ι (at1 G a b)).1 w = J ⟨at1 G a b, vminus_mem hG a b⟩ w :=
        fun a b w => hι _ _ w
      apply Subtype.ext; funext w
      simp only [Submodule.coe_sum, Finset.sum_apply, shift_apply, hι', ZeroMemClass.coe_zero, Pi.zero_apply]
      exact hm G hG w)
    (fun x hx => by rw [hev, hι x hx]; exact h0 _)
  intro x w
  have := key w x.1 x.2
  rw [hev, ew_shift, List.nil_append, hι x.1 x.2] at this
  exact this
end GlobalTheory.Jet.Germ
