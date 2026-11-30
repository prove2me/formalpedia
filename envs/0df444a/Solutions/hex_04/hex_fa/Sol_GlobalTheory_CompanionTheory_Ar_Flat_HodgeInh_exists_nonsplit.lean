-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.exists_nonsplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:23:39.560084+00:00
-- url     : https://prove2.me/submissions/cd46e67f-c40a-48bd-a744-a24b263cbae8

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_6b.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_eigProj_actH
import Theorems.hex_89.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_degZero_hodge
import Theorems.hex_7f.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_finrank_Ki
import Theorems.hex_60.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_exists_i
import Theorems.hex_a4.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_not_isUnit_two
import Theorems.hex_b9.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_algebraMap_mem_regAt
import Theorems.hex_a8.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_mem_regAt
import Theorems.hex_5c.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_CoordModel_spec_all
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
attribute [local instance] cyc
attribute [local instance] cm
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution : ∃ 𝓗 : HodgeLat (ξ := CoordModel.gen (𝓞 Ki) Ki)
    (fun p => Submodule.span (regAt _ p) {(1 : Ki)}) (scal Ki (chi (RingHom.id Ki))) cj 1,
    (∃ p, ((1, 0) : Ki × Module.Dual Ki Ki) ∉ 𝓗.HL p ∧ ((1, 0) : Ki × Module.Dual Ki Ki) ∈ 𝓗.quot (RingHom.id Ki) p) ∧
      ∀ ϖ, 𝓗.DegZero (RingHom.id Ki) ϖ := by
  obtain ⟨ω, h2, h0, hdvd⟩ := exists_i
  have hω : ω - cj ω ≠ 0 := by rw [h2]; exact mul_ne_zero two_ne_zero h0
  have hA : ∀ p a, chi (RingHom.id Ki) a ∈ regAt (CoordModel.gen (𝓞 Ki) Ki) p := fun p a =>
    CoordModel.algebraMap_mem_regAt _ _ p a
  refine ⟨hodge (RingHom.id Ki) cj ω hA finrank_Ki hω hdvd _
    (fun p => latH _ (chi (RingHom.id Ki) (ω - cj ω)) 1)
    (fun p => ⟨⊤, trivial, 1, one_ne_zero, fun _ _ => ⟨rfl, rfl⟩⟩), ?_,
    fun ϖ => (degZero_hodge _ _ _ _ _ _ _ _ _ _ ϖ).2 (numTrivMod_of_gen (fun _ => ⟨one_ne_zero, rfl⟩) ϖ)⟩
  obtain ⟨m, hm, hm2⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 not_isUnit_two)
  refine ⟨⟨⟨m, hm.isPrime⟩, CoordModel.spec_all _ _ _⟩, ?_, ?_⟩
  · rintro ⟨-, h⟩
    obtain ⟨r, s, hs, e⟩ := (CoordModel.mem_regAt _ _ _ _).1 h
    apply hs
    have h1 : algebraMap (𝓞 Ki) Ki (ω - cj ω) ≠ 0 := by
      rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    have : s = (ω - cj ω) * r := by
      apply FaithfulSMul.algebraMap_injective (𝓞 Ki) Ki
      rw [map_mul, ← e]
      simp only [chi, RingHom.comp_apply, RingHom.id_apply, LinearMap.zero_apply]
      field_simp
      ring
    rw [this, h2]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hm2)
  · refine ⟨gen (chi (RingHom.id Ki) (ω - cj ω)) 1, ⟨by simp [gen, one_mem], by simp [gen, zero_mem]⟩, ?_⟩
    exact eigProj_actH _ cj ω hω _
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
