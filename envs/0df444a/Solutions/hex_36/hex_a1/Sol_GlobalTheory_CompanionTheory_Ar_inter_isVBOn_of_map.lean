-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.inter_isVBOn_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:42:36.966367+00:00
-- url     : https://prove2.me/submissions/6ec1df9e-c170-4a1b-9976-2308bb9ad01c

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameOpenNeighbourhoodStatement
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_df.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLocalOrderFractionStatement
import Definitions.hex_a5.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplit
import Theorems.hex_86.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_SatSub_eq_zero_of_mem
import Theorems.hex_b0.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_SatSub_sup_inf_eq
import Theorems.hex_fc.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_SatSub_span_cat
import Theorems.hex_83.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_SatSub_exists_frame
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_2d.hex_80.Thm_GlobalTheory_T_coherent_lattice_closure
import Theorems.hex_0d.hex_77.Thm_GlobalTheory_T_frame_open_neighbourhood
import Theorems.hex_24.hex_ff.Thm_GlobalTheory_T_regAt_local_order_fraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open Submodule Module SatSub
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type)
    [AddCommGroup E] [Module Ω E] (L : Lat ξ E) (T : Set (Cpt ξ)) (g s : ℕ) (W V : Submodule Ω E)
    (W' : Submodule Ω (E ⧸ V)), V ≤ W → L.IsVBOn T g W → (L.map V.mkQ).IsVBOn T s W' →
    (L.inter V).IsVBOn T (Module.finrank Ω V) V ∧
      ∀ p ∈ T, ∃ Q : Submodule (regAt ξ p) E, Disjoint Q (L.inter V p) ∧ Q ⊔ L.inter V p = L p := by
  intro X Ω _ ξ E _ _ L T g s W V W' hVW hL hM
  have hcoh : L.IsCohOn T := (GlobalTheory.T.coherent_lattice_closure X Ω ξ E E L L T).1 g W hL
  have key : ∀ p ∈ T, ∃ (k : ℕ) (e : Fin s → E) (n : Fin k → E), LinearIndependent Ω (cat e n) ∧
      L p = span (regAt ξ p) (Set.range e) ⊔ span (regAt ξ p) (Set.range n) ∧
      (LinearIndependent Ω fun i => V.mkQ (e i)) ∧ (∀ j, n j ∈ V) ∧ span Ω (Set.range n) = V := fun p hp => by
    have := (GlobalTheory.T.regAt_local_order_fraction X Ω ξ).1 p
    obtain ⟨U, hU, b, hbW, hb⟩ := hL p hp
    obtain ⟨U', hU', c, -, hc⟩ := hM p hp
    obtain ⟨hb1, hb2⟩ := hb p hp hU
    obtain ⟨hc1, hc2⟩ := hc p hp hU'
    exact exists_frame (regAt ξ p) hVW (L p) b hb1 hbW hb2 c hc1 hc2
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨k, e, n, hf, hP, hc, hn, hnV⟩ := key p hp
    have hnI : LinearIndependent Ω n := by
      have h := hf.comp _ ((finSumFinEquiv (m := s) (n := k)).injective.comp Sum.inr_injective)
      simpa [cat, Function.comp_def] using h
    have hk : k = Module.finrank Ω V := by
      rw [← hnV, finrank_span_eq_card hnI]; simp
    subst hk
    obtain ⟨U, hU, h⟩ := GlobalTheory.T.frame_open_neighbourhood X Ω ξ E L T _ (cat e n) p hcoh hp
      ⟨hf, by rw [span_cat]; exact hP⟩
    refine ⟨U, hU, n, hnV, fun q hq hqU => ⟨hnI, ?_⟩⟩
    obtain ⟨-, h2⟩ := h q hq hqU
    rw [span_cat] at h2
    change L q ⊓ V.restrictScalars (regAt ξ q) = _
    rw [h2]
    exact sup_inf_eq (regAt ξ q) hc hn
  · obtain ⟨k, e, n, hf, hP, hc, hn, hnV⟩ := key p hp
    have hint : L.inter V p = span (regAt ξ p) (Set.range n) := by
      change L p ⊓ V.restrictScalars (regAt ξ p) = _
      rw [hP]
      exact sup_inf_eq (regAt ξ p) hc hn
    refine ⟨span (regAt ξ p) (Set.range e), ?_, by rw [hint, ← hP]⟩
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hxV : x ∈ V := by
      rw [hint] at hx'
      exact (span_le.2 (by rintro _ ⟨j, rfl⟩; exact hn j) : span Ω (Set.range n) ≤ V)
        (span_le_restrictScalars (regAt ξ p) Ω _ hx')
    exact eq_zero_of_mem hc (span_le_restrictScalars (regAt ξ p) Ω _ hx) hxV
end GlobalTheory.CompanionTheory.Ar
