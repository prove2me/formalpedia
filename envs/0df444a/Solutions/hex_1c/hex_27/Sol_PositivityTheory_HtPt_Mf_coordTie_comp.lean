-- Prove2me | solution 1 for PositivityTheory.HtPt.Mf.coordTie_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:21.35772+00:00
-- url     : https://prove2.me/submissions/cc44f416-e359-46ac-9af0-b1dbe9611292

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsClopenSpecializationsGenPt
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EssFiniteTypeOfFiniteDimensional
import Definitions.hex_43.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfBase
import Definitions.hex_5c.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfCoords
import Theorems.hex_21.hex_d7.Thm_PositivityTheory_HtPt_Mf_regAt_push
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint
noncomputable section
namespace PositivityTheory.HtPt.Mf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
section
variable {o : Type} [CommRing o] [Algebra o Ω] {n : ℕ} {t : Fin (n + 1) → Ω} {ht : t ≠ 0}
  {ξ : Sp Ω ⟶ X} {i : X ⟶ PSpace o n}
end
private theorem inChart_push_iff {W : Scheme.{0}} (ξ : Sp Ω ⟶ W) (f : W ⟶ X) [SurjectiveOnStalks f]
    {κ : Type} (x : κ → Ω) (c : κ) (p : Cpt ξ) :
    InChart (ξ ≫ f) x c (push ξ f p) ↔ InChart ξ x c p := by
  unfold GlobalTheory.CompanionTheory.Ar.InChart
  rw [regAt_push]
end PositivityTheory.HtPt.Mf
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace PositivityTheory.HtPt.Mf
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω} {W : Scheme.{0}}
    {ξ : Sp Ω ⟶ W} (f : W ⟶ X) [IsOpenImmersion f] (hξ : IsCptGen (ξ ≫ f))
    (hr : ∀ q : Cpt (ξ ≫ f), ∃ p, push ξ f p = q) (h : CoordTie o ξ x) : CoordTie o (ξ ≫ f) x := by
  haveI : SurjectiveOnStalks f := inferInstance
  refine ⟨hξ, fun q => ?_, fun c hc => ?_, fun c hc a => ?_⟩
  · obtain ⟨p, rfl⟩ := hr q
    obtain ⟨c, hc⟩ := h.cover p
    exact ⟨c, (inChart_push_iff ξ f x c p).mpr hc⟩
  · obtain ⟨V, hV, hVmem⟩ := h.affine c hc
    refine ⟨f ''ᵁ V, hV.image_of_isOpenImmersion f, fun q => ?_⟩
    constructor
    · rintro ⟨q', hq'V, rfl⟩
      obtain ⟨h', hin⟩ := (hVmem q').mp hq'V
      exact ⟨(push ξ f ⟨q', h'⟩).2, (inChart_push_iff ξ f x c ⟨q', h'⟩).mpr hin⟩
    · rintro ⟨hq, hin⟩
      obtain ⟨p, hp⟩ := hr ⟨q, hq⟩
      have hin' : InChart (ξ ≫ f) x c (push ξ f p) := by
        rw [hp]
        exact hin
      have hpV : p.1 ∈ V := (hVmem p.1).mpr ⟨p.2, (inChart_push_iff ξ f x c p).mp hin'⟩
      have hq' : f p.1 = q := congrArg Subtype.val hp
      exact ⟨p.1, hpV, hq'⟩
  · rw [h.ring c hc a]
    constructor
    · intro H q hq
      obtain ⟨p, rfl⟩ := hr q
      rw [regAt_push]
      exact H p ((inChart_push_iff ξ f x c p).mp hq)
    · intro H p hp
      have hm := H (push ξ f p) ((inChart_push_iff ξ f x c p).mpr hp)
      rwa [regAt_push] at hm
end PositivityTheory.HtPt.Mf
