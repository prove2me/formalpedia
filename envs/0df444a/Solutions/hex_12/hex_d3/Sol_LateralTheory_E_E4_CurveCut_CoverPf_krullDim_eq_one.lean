-- Prove2me | solution 1 for LateralTheory.E.E4.CurveCut.CoverPf.krullDim_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:37:04.362556+00:00
-- url     : https://prove2.me/submissions/09dfaab0-0a27-471e-9e4a-31f6c76b4807

import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_3e.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ProperLineCovers_CoverPf
import Theorems.hex_8e.hex_ba.Thm_GlobalTheory_AffinePoints_trdeg_eq_of_etale
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.CurveCut LateralTheory.E.E4.CurveCut.CoverPf
open LateralTheory.E.E4
namespace LateralTheory.E.E4.CurveCut.CoverPf
theorem _root_.solution {Ω : Type} [Field Ω] {C : Scheme.{0}} (c : C ⟶ Sp Ω) (hc : IsCurve c)
    (W : C.Opens) (hW : IsAffineOpen W) (hWn : (W : Set C).Nonempty) :
    ringKrullDim Γ(C, W) = ((1 : ℕ) : WithBot ℕ∞) := by
  have hI0 : IsIntegral C := hc.1
  have : Nonempty W := hWn.to_subtype
  have : IsDomain Γ(C, W) := inferInstance
  obtain ⟨hI, _, hS⟩ := hc
  have : Nonempty W := hWn.to_subtype
  have hL : LocallyOfFiniteType c := inferInstance
  let e : Ω ≃+* Γ(Sp Ω, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv.symm
  let ψ := (c.appLE ⊤ W le_top).hom
  let φ : Ω →+* Γ(C, W) := ψ.comp (e : Ω →+* Γ(Sp Ω, ⊤))
  letI : Algebra Ω Γ(C, W) := φ.toAlgebra
  have hφ : φ.FiniteType := by
    have h1 : ψ.FiniteType :=
      HasRingHomProperty.appLE @LocallyOfFiniteType c hL ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ (by simp)
    exact h1.comp (RingHom.FiniteType.of_surjective _ e.surjective)
  have : Algebra.FiniteType Ω Γ(C, W) := hφ
  have hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) ψ :=
    HasRingHomProperty.appLE (@SmoothOfRelativeDimension 1) c hS ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ (by simp)
  obtain ⟨s, hs, hst⟩ := hloc
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ s, t ≠ 0 := by
    by_contra h
    push Not at h
    have hle : Ideal.span s ≤ ⊥ := Ideal.span_le.mpr (fun x hx => by simp [h x hx])
    rw [hs] at hle
    exact one_ne_zero (Ideal.mem_bot.mp (hle (Submodule.mem_top : (1 : Γ(C, W)) ∈ ⊤)))
  have h1 : ((algebraMap Γ(C, W) (Localization.Away t)).comp φ).IsStandardSmoothOfRelativeDimension 1 :=
    (hst t ht).comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv e)
  have hs0 : Submonoid.powers t ≤ nonZeroDivisors Γ(C, W) := powers_le_nonZeroDivisors_of_noZeroDivisors ht0
  have : IsDomain (Localization.Away t) := IsLocalization.isDomain_localization hs0
  have hEq : algebraMap Ω (Localization.Away t) = (algebraMap Γ(C, W) (Localization.Away t)).comp φ :=
    IsScalarTower.algebraMap_eq _ _ _
  rw [← hEq] at h1
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 Ω (Localization.Away t) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mp h1
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 Ω (Localization.Away t)
  have h2 := GlobalTheory.AffinePoints.trdeg_eq_of_etale g hg
  have : FaithfulSMul Γ(C, W) (Localization.Away t) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsLocalization.injective _ hs0)
  have : Algebra.IsAlgebraic Γ(C, W) (Localization.Away t) := IsLocalization.isAlgebraic _ (Submonoid.powers t)
  rw [GlobalTheory.trdeg_eq_of_isAlgebraic_top Ω Γ(C, W) (Localization.Away t)] at h2
  exact GlobalTheory.ringKrullDim_eq_of_trdeg_eq Ω Γ(C, W) h2
end LateralTheory.E.E4.CurveCut.CoverPf
