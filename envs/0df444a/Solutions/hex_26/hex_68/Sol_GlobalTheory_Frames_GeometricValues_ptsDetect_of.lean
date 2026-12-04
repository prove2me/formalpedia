-- Prove2me | solution 1 for GlobalTheory.Frames.GeometricValues.ptsDetect_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:30:04.234324+00:00
-- url     : https://prove2.me/submissions/785fd0bd-8414-4b1b-9b97-5ec91d31f491

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegralityStatement
import Definitions.hex_6a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PointsDetectFrobeniusSections
import Theorems.hex_8e.hex_37.Thm_GlobalTheory_Frames_GeometricValues_eq_zero_of_forall_algClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Frames
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory.Frames.GeometricValues
namespace GlobalTheory.Frames.GeometricValues
theorem _root_.solution {K : Type} [Field K] {ι : Type} [Fintype ι]
    (pts : ∀ (S : Type) [CommRing S] [Algebra K S], Type)
    (mapR : ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T],
      (S →ₐ[K] T) → pts S → pts T → Prop)
    (borR : ∀ {S : Type} [CommRing S] [Algebra K S], (ι → Sˣ) → pts S → pts S → Prop)
    (hW : EvalWD pts mapR)
    (hB : ∀ (S : Type) [CommRing S] [Algebra K S] (T : Type) [CommRing T] [Algebra K T] (φ : S →ₐ[K] T)
      (y : pts S), ∃ z : pts T, mapR φ y z)
    (e : ι → ℕ) : PtsDetect pts mapR borR e := by
  intro g hg h
  funext p y
  have : IsReduced p.R := (Ideal.isRadical_iff_quotient_reduced p.I).mp p.rad
  refine eq_zero_of_forall_algClosed (K := K) (g p y) ?_
  intro Ω _ _ _ φ
  obtain ⟨z, hz⟩ := hB p.R Ω φ y
  have hT : FromTest pts mapR z := ⟨p, φ, y, hz⟩
  have h0 := h Ω z
  unfold evalAt at h0
  rw [dif_pos hT] at h0
  rw [← h0]
  exact hW g hg.1 Ω p _ φ _ y _ z hz hT.choose_spec.choose_spec.choose_spec
end GlobalTheory.Frames.GeometricValues
