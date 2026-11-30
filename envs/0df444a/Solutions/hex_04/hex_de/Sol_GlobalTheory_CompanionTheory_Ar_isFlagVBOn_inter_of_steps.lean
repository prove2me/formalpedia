-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.isFlagVBOn_inter_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:48:21.846103+00:00
-- url     : https://prove2.me/submissions/644d7a42-d8e1-4a96-9081-99d3d3639d1f

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_f2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameOpenNeighbourhoodStatement
import Definitions.hex_dc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplitStatement
import Definitions.hex_df.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLocalOrderFractionStatement
import Definitions.hex_0f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFlagVectorBundle
import Theorems.hex_03.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_FlagVB_flagStep_min
import Theorems.hex_5e.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_FlagVB_flagStep_last
import Theorems.hex_91.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_FlagVB_finrank_flagStep
import Theorems.hex_60.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_FlagVB_exists_adapted
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_2d.hex_80.Thm_GlobalTheory_T_coherent_lattice_closure
import Theorems.hex_0d.hex_77.Thm_GlobalTheory_T_frame_open_neighbourhood
import Theorems.hex_1d.hex_4f.Thm_GlobalTheory_T_lattice_sub_quotient_split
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat ξ E) (T : Set (Cpt ξ)) (g r : ℕ) (W : Submodule Ω E) (b₀ : Fin r → E), LinearIndependent Ω b₀ → (∀ k, b₀ k ∈ W) → L.IsVBOn T g W → (∀ n : ℕ, ∃ s W', (L.map (flagStep Ω b₀ n).mkQ).IsVBOn T s W') → (L.inter (Submodule.span Ω (Set.range b₀))).IsFlagVBOn T b₀ := by
  intro X Ω _ ξ E _ _ L T g r W b₀ hli hW hL hq p hp
  classical
  haveI : IsLocalRing (regAt ξ p) := (GlobalTheory.T.regAt_local_order_fraction X Ω ξ).1 p
  have hFW : ∀ n, flagStep Ω b₀ n ≤ W := fun n =>
    Submodule.span_le.2 (by
      rintro _ ⟨k, -, rfl⟩
      exact hW k)
  have hv : ∀ n, (L.inter (flagStep Ω b₀ n)).IsVBOn T (Module.finrank Ω (flagStep Ω b₀ n)) (flagStep Ω b₀ n) ∧
      ∀ p ∈ T, ∃ Q : Submodule (regAt ξ p) E, Disjoint Q (L.inter (flagStep Ω b₀ n) p) ∧
        Q ⊔ L.inter (flagStep Ω b₀ n) p = L p := fun n => by
    obtain ⟨s, W', h⟩ := hq n
    exact GlobalTheory.T.lattice_sub_quotient_split X Ω ξ E L T g s W (flagStep Ω b₀ n) W' (hFW n) hL h
  obtain ⟨c, h1, h2⟩ := FlagVB.exists_adapted (regAt ξ p) (L p) b₀ (fun n hn => by
      obtain ⟨U, hU, d, hd, hfr⟩ := (hv n).1 p hp
      obtain ⟨hd1, hd2⟩ := hfr p hp hU
      exact ⟨_, FlagVB.finrank_flagStep hli hn, d, hd1, hd, hd2⟩)
    (fun n => (hv n).2 p hp)
  let b : Fin r → E := fun k => c k
  have himg : ∀ i, b '' {k | (k : ℕ) < i} = c '' Set.Iio (min i r) := fun i => by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, lt_min hk k.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hk' := lt_min_iff.1 (show k < min i r from hk)
      exact ⟨⟨k, hk'.2⟩, hk'.1, rfl⟩
  have hflag : ∀ i, flagStep Ω b i = flagStep Ω b₀ i := fun i => by
    rw [FlagVB.flagStep_min b₀ i, ← h1 (min i r) (min_le_right _ _), ← himg i]
    rfl
  have hrange : Set.range b = c '' Set.Iio r := by
    have := himg r
    rw [min_self] at this
    rw [← this]
    ext x
    simp
  have hspan : Submodule.span Ω (Set.range b) = flagStep Ω b₀ r := by
    rw [hrange, h1 r le_rfl]
  have hlib : LinearIndependent Ω b := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan, FlagVB.finrank_flagStep hli le_rfl]
    simp
  have hV : Submodule.span Ω (Set.range b₀) = flagStep Ω b₀ r := (FlagVB.flagStep_last b₀).symm
  have hframe : (L.inter (Submodule.span Ω (Set.range b₀))).IsFrameAt b p := by
    refine ⟨hlib, ?_⟩
    rw [hV, hrange]
    exact h2
  have hcoh : (L.inter (Submodule.span Ω (Set.range b₀))).IsCohOn T := by
    have hvb := (hv r).1
    rw [← hV] at hvb
    exact (GlobalTheory.T.coherent_lattice_closure X Ω ξ E E (L.inter (Submodule.span Ω (Set.range b₀))) (L.inter (Submodule.span Ω (Set.range b₀))) T).1 _ _ hvb
  obtain ⟨U, hU, hall⟩ := GlobalTheory.T.frame_open_neighbourhood X Ω ξ E _ T r b p hcoh hp hframe
  exact ⟨U, hU, b, hflag, hall⟩
end GlobalTheory.CompanionTheory.Ar
