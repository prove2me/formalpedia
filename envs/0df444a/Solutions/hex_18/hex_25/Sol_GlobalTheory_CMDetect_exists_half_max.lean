-- Prove2me | solution 1 for GlobalTheory.CMDetect.exists_half_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:03.027793+00:00
-- url     : https://prove2.me/submissions/dac9f17d-2110-41a8-81fb-f9730a8cba2d

import Mathlib
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_ae.hex_fe.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMajorantFlags
import Definitions.hex_ad.hex_25.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodCmPointAtCmBasisFrame
import Definitions.hex_b1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FramePolynomialEquivariantAndNeZero
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReadingLinearIndependentAndInjective
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_30.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodCmPtFrPolyNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj GlobalTheory.LamT
open GlobalTheory GlobalTheory.CMDetect
namespace GlobalTheory.CMDetect
theorem _root_.solution {α : Type} (s : Set α) (f : α → ℝ) (C : ℝ) (hC : ∀ x ∈ s, f x ≤ C) {x₁ : α} (hx₁ : x₁ ∈ s)
    (hpos : 0 < f x₁) : ∃ z ∈ s, (∀ x ∈ s, f x ≤ 2 * f z) ∧ 0 < f z := by
  have hb : BddAbove (f '' s) := ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC x hx⟩
  have hle : ∀ x ∈ s, f x ≤ sSup (f '' s) := fun x hx => le_csSup hb ⟨x, hx, rfl⟩
  have h1 := hle x₁ hx₁
  obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (s := f '' s) ⟨_, x₁, hx₁, rfl⟩
    (show sSup (f '' s) / 2 < sSup (f '' s) by linarith)
  exact ⟨z, hz, fun x hx => by linarith [hle x hx], by linarith⟩
end GlobalTheory.CMDetect
