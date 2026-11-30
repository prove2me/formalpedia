-- Prove2me | solution 1 for GlobalTheory.Relabel.TwIso.tauHom_qTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:25.998865+00:00
-- url     : https://prove2.me/submissions/eccbb55d-c00c-4546-be1b-437a107fa68b

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_c3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistIsoTorsionRepresentativeMulEquiv
import Theorems.hex_3c.hex_e4.Thm_GlobalTheory_Relabel_TwIso_twistMap_nsmul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
noncomputable section
open GlobalTheory GlobalTheory.Relabel GlobalTheory.Relabel.TwIso
variable {O : Type} [CommRing O] {N N' : NumD O} {k : ℕ} (β : N.Form k) (u : Oˣ)
variable {β u} (J : NumD.Iso (N.twist β u) N')
namespace GlobalTheory.Relabel.TwIso
theorem _root_.solution {r : Oˣ} {j : ℕ} (h : r ^ j = u) (z : N.X) : tauHom J h (N.qTriv j z) = N'.qTriv j (J.e z) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact congrArg Multiplicative.ofAdd (map_nsmul J.e j z)
  · exact (congrArg (isoG J) ((twistMap_nsmul β u r j z (N.io z)).trans
      (show twP β u (r ^ j) z (N.io z) = (N.twist β u).io z by rw [h, twistMap_io]))).trans (isoG_io J z)
end GlobalTheory.Relabel.TwIso
