-- Prove2me | Definitions.hex_1a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntB
-- name    : Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:42:10.161255+00:00
-- url     : https://prove2.me/theorems/1a2a95cd-b530-58dc-a43d-4140c456cc76
-- title:
--   GLie Int B
-- statement:
--   Definitions and structural lemmas for GLie Int B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GLieIntB.lean

import Definitions.hex_20.hex_6a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GLieIntA
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
namespace PositivityTheory.Xgf.isogeny_decomposition_product
variable {R : Type} [CommRing R]
def toR {A : Over (Sp R)} (t : epsAt (𝟙 (Sp R)) ⟶ A) : epsR R ⟶ A :=
  Over.homMk t.left (by simp [Over.w t])
end PositivityTheory.Xgf.isogeny_decomposition_product
end


