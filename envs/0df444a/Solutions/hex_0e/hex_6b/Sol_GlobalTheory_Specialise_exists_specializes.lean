-- Prove2me | solution 1 for GlobalTheory.Specialise.exists_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:20:03.81826+00:00
-- url     : https://prove2.me/submissions/72f25f27-cb87-4d87-8aee-5a9f6a5ba464

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Theorems.hex_63.hex_37.Thm_GlobalTheory_Specialise_Specializes_of_away
import Theorems.hex_c5.hex_cd.Thm_GlobalTheory_Specialise_exists_extension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Specialise
open GlobalTheory.Points GlobalTheory.AmpleSpan
variable {R K C : Type} [CommRing R] [Field K] [Field C] {i : R →+* K} {X S : Scheme.{0}} {p : X ⟶ S}
  {H : LB X} {ι : Type} {t : ι → LB.Sec H} {b : Sp R ⟶ S} {x : Sp K ⟶ X} {r : ι → R}
namespace GlobalTheory.Specialise
theorem _root_.solution [S.IsSeparated] (ht : EmbedsBy p t) (hi : Function.Injective i) (ev : R →+* C)
    (hb : x ≫ p = spMap i ≫ b) (hx : HasCoords x t fun l => i (r l)) {m : ι} (hm : ev (r m) ≠ 0) :
    ∃ y : Sp C ⟶ X, Specializes hi ev p b x y := by
  obtain ⟨ξ, -, hp, rfl⟩ := exists_extension ht hb hx (ne_zero_of_ev hi hm)
  exact ⟨_, .of_away hi ev hm hp⟩
end GlobalTheory.Specialise
