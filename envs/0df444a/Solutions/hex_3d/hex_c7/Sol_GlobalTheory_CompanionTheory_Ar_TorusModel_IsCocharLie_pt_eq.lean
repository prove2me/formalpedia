-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TorusModel.IsCocharLie.pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:56:20.878131+00:00
-- url     : https://prove2.me/submissions/b9855d47-39fd-4d7e-a767-a03c7b392ff3

import Mathlib
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusModel
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
namespace GlobalTheory.CompanionTheory.Ar.TorusModel
namespace IsCocharLie
theorem _root_.solution {R : Type} [CommRing R] {x : Sp R ⟶ S} {M M' : LieModel (splitTorus S X) x (X →+ R)}
    (h : IsCocharLie M) (h' : IsCocharLie M') : M.pt = M'.pt :=
  funext fun δ => charVal_ext fun χ => (h δ χ).trans (h' δ χ).symm
end IsCocharLie
end GlobalTheory.CompanionTheory.Ar.TorusModel
