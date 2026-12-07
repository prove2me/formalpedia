-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaSplit.exists_ratPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:07.538898+00:00
-- url     : https://prove2.me/submissions/3fbc1c9b-e151-42dd-a697-98385646ca6d

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_a8.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibilityStatement
import Definitions.hex_65.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOneStatement
import Definitions.hex_cb.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparateStatement
import Definitions.hex_2f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissibleStatement
import Definitions.hex_22.hex_be.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualStatement
import Definitions.hex_49.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SplitQuadraticAlgebraOrderStatement
import Definitions.hex_ca.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SeesawThetaDualPair
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSplit
variable {F : Type} [Field F] {E : Type} [Field E] [Algebra F E] (A : Type) [CommRing A] [Algebra F A]
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
namespace GlobalTheory.CompanionTheory.ThetaSplit
theorem _root_.solution [Nontrivial A] (c : E →ₐ[F] E) (J : Matrix β β E) (g : UG (cA A c) (J.map (inc (F := F) A)))
    (γ : Matrix β β E) (hg : ((g : GL β (A ⊗[F] E)) : Matrix β β (A ⊗[F] E)) = γ.map (inc (F := F) A)) :
    ∃ g₀, ratPt A c J g₀ = g := by
  have hi : Function.Injective (inc (F := F) (E := E) A) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F A).injective
  haveI : Nontrivial (A ⊗[F] E) := hi.nontrivial
  have hd : γ.det ≠ 0 := by
    intro h0
    have hu : IsUnit ((g : GL β (A ⊗[F] E)) : Matrix β β (A ⊗[F] E)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)
    rw [hg, show (γ.map (inc (F := F) A)).det = inc (F := F) A γ.det from (RingHom.map_det _ _).symm, h0,
      map_zero] at hu
    exact not_isUnit_zero hu
  refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero γ hd, ?_⟩, Subtype.ext (Units.ext hg.symm)⟩
  have h : ((g : GL β (A ⊗[F] E)) : Matrix β β (A ⊗[F] E))ᵀ * J.map (inc (F := F) A) *
      ((g : GL β (A ⊗[F] E)) : Matrix β β (A ⊗[F] E)).map (cA A c) = J.map (inc (F := F) A) := g.2
  rw [hg, map_cA, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul] at h
  exact Matrix.map_injective hi h
end GlobalTheory.CompanionTheory.ThetaSplit
