-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeConj.snd_val_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:17:50.474575+00:00
-- url     : https://prove2.me/submissions/2e4d896f-beb4-4f71-95f8-2521bf3de547

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1d.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductConjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeConj
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeConj
theorem _root_.solution (v : epsR ℂ ⟶ A) (U : A.left.Opens) (h0 : ⊤ ≤ v.left ⁻¹ᵁ U)
    (hU : ⊤ ≤ (spMap (dualMap (starRingEnd ℂ)) ≫ v.left) ⁻¹ᵁ U) (f : Γ(A.left, U)) :
    TrivSqZeroExt.snd (show DualNumber ℂ from (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom.hom
        (((spMap (dualMap (starRingEnd ℂ)) ≫ v.left).appLE U ⊤ hU).hom f)) =
      starRingEnd ℂ (TrivSqZeroExt.snd (show DualNumber ℂ from
        (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom.hom ((v.left.appLE U ⊤ h0).hom f))) := by
  have e := val_spMap (dualMap (starRingEnd ℂ)) v.left U h0 hU f
  exact (congrArg TrivSqZeroExt.snd e).trans (by simp [dualMap])
end GlobalTheory.CompanionTheory.Ar.HodgeConj
