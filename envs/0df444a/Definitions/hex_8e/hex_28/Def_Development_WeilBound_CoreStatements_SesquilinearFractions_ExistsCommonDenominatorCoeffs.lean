-- Prove2me | Definitions.hex_8e.hex_28.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsCommonDenominatorCoeffs
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsCommonDenominatorCoeffs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:58:56.192884+00:00
-- url     : https://prove2.me/theorems/8e28a611-840c-56ba-ad71-24cafb557c7e
-- title:
--   Exists Common Denominator Coeffs
-- statement:
--   Definitions and structural lemmas for Exists Common Denominator Coeffs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsCommonDenominatorCoeffs.lean

import Definitions.hex_a0.hex_50.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DCompl
import Theorems.hex_cd.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Fl_projectionCoeffs_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def projectionCoeffsAddHom (D : Datum H) {p : ℕ} (x' : Fin p → D.La) (a : Fin p) : D.La →+ E :=
  AddMonoidHom.mk' (fun y => projectionCoeffs D x' y a) (fun y y' => by rw [projectionCoeffs_add]; rfl)
end GlobalTheory.CompanionTheory.Ar.Fl
end


