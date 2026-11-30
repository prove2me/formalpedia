-- Prove2me | solution 1 for GlobalTheory.Published.EllipticMainTheoremCM.exists_idele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:17:56.93523+00:00
-- url     : https://prove2.me/submissions/f5bed40f-6d31-4d21-9625-79fcab96ab5d

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Theorems.hex_6d.hex_6b.Thm_GlobalTheory_Published_exists_restrictsTo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
open GlobalTheory GlobalTheory.Published
open GlobalTheory.EllipticCM
namespace GlobalTheory.Published
namespace EllipticMainTheoremCM
theorem _root_.solution (h : EllipticMainTheoremCM) {K : Type} [Field K]
    [NumberField K] [IsTotallyComplex K] [Algebra K ℂ] (h2 : Module.finrank ℚ K = 2)
    (hA : GlobalReciprocity K) (σ : ℂ ≃ₐ[K] ℂ) :
    ∃ t : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ,
      ∀ (X : WeierstrassCurve ℂ) [X.IsElliptic] (𝔞 : FractionalIdeal (𝓞 K)⁰ K) (h𝔞 : 𝔞 ≠ 0)
        (ξ : (ℂ ⧸ idealSub 𝔞) ≃+ X.toAffine.Point), IsAnalyticIso ξ → Transports σ t h𝔞 ξ := by
  obtain ⟨Art, hArt⟩ := hA
  obtain ⟨a, ha⟩ := exists_restrictsTo σ
  obtain ⟨c, rfl⟩ := hArt.2.1 a
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective c
  exact ⟨finitePart s, fun X _ 𝔞 h𝔞 ξ hξ => h K h2 Art hArt σ s ha X 𝔞 h𝔞 ξ hξ⟩
end EllipticMainTheoremCM
end GlobalTheory.Published
