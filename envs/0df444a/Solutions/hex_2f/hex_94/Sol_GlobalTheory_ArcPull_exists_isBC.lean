-- Prove2me | solution 1 for GlobalTheory.ArcPull.exists_isBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:57:38.331942+00:00
-- url     : https://prove2.me/submissions/869a31a5-8b13-4b35-b03f-81dfc1a5617d

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Theorems.hex_a8.hex_9f.Thm_GlobalTheory_ArcPull_isBC_pullArc
import Theorems.hex_73.hex_52.Thm_GlobalTheory_ArcPull_nonempty_psiOn_top
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_DegPull_exists_isPullDeg
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
open NumberField GlobalTheory.TorusExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' O'' : Type} [CommRing O'] [IsDomain O']
  [CommRing O''] [IsDomain O''] {b : O →+* O'}
variable (hG : GlobalFnsSt) {f : O' →+* O''} (hf : Function.Injective f) (a : ArcIn D l β O' b) {D' : DegPre O''}
  (hD : IsPullDeg f a.D₀ D')
namespace GlobalTheory.ArcPull
theorem _root_.solution (hP : PolBaseChangeSt) (hG : GlobalFnsSt) {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Host E} {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {O' O'' : Type}
    [CommRing O'] [IsDomain O'] [CommRing O''] [IsDomain O''] {b : O →+* O'} (a : ArcIn D l β O' b) (f : O' →+* O'')
    (hf : Function.Injective f) :
    ∃ (a' : ArcIn D l β O'' (f.comp b)) (hD : IsPullDeg f a.D₀ a'.D₀), IsBC f a a' hD ∧ a'.D₀.P.g = a.D₀.P.g := by
  obtain ⟨D', hD, -, hg⟩ := DegPull.exists_isPullDeg hP O' O'' f a.D₀ ⊤ (nonempty_psiOn_top _ a.gen) trivial
  exact ⟨pullArc hG hf a hD, hD, isBC_pullArc hG hf a hD, hg⟩
end GlobalTheory.ArcPull
