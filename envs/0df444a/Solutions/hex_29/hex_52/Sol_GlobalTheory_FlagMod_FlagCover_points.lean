-- Prove2me | solution 1 for GlobalTheory.FlagMod.FlagCover.points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:09:27.9855+00:00
-- url     : https://prove2.me/submissions/bdf0708c-149d-46d5-8217-8630f3115a6e

import Mathlib
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
import Theorems.hex_63.hex_e8.Thm_GlobalTheory_FlagMod_FlagCover_pt_frBor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_82.hex_c4.Thm_GlobalTheory_FlagMod_exists_chart_of_isLocalRing
import Theorems.hex_23.hex_73.Thm_GlobalTheory_FlagMod_frX_snd
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AllWt (secZ Weight exOf Psi)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
open GlobalTheory.FlagMod.FlagCover
variable (X : FlagCover Y) {S S' : Type} [CommRing S] [Algebra c.F S] [CommRing S'] [Algebra c.F S']
namespace GlobalTheory.FlagMod.FlagCover
theorem _root_.solution [IsLocalRing S] :
    (∀ w : Sp S ⟶ X.Yo, w ≫ pullback.snd _ _ ≫ pullback.snd _ _ = spMap (algebraMap c.F S) ↔ ∃ P, X.pt P = w) ∧
      ∀ P P' : FrPt Xo c S, X.pt P = X.pt P' ↔ ∃ t, FrBor t P P' := by
  refine ⟨fun w => ⟨fun hw => ?_, ?_⟩, fun P P' => ⟨fun e => ?_, fun ⟨t, h⟩ => X.pt_frBor h⟩⟩
  · obtain ⟨k, hz⟩ := exists_chart_of_isLocalRing X.F.cover (w ≫ X.inc)
    exact (X.exists_chartFr w hw k hz).imp fun _ h => h.2
  · rintro ⟨P, rfl⟩
    rw [← Category.assoc, pt_snd, frX_snd]
  · have e' : X.ptY P = X.ptY P' := by rw [← pt_inc, e, pt_inc]
    obtain ⟨k, hz⟩ := exists_chart_of_isLocalRing X.F.cover (X.ptY P)
    obtain ⟨Q, hQ⟩ := X.top.exists_chartFr (frX_snd P) (X.lies_ptY P).1 k hz
    obtain ⟨t, ht⟩ := hQ.exists_frBor (X.lies_ptY P)
    obtain ⟨t', ht'⟩ := hQ.exists_frBor (e' ▸ X.lies_ptY P')
    obtain ⟨-, g1, g2, -⟩ := BorelGroupoid.frBor_groupoid E H Dw l Xo c S
    exact ⟨_, g1 _ _ _ _ _ (g2 _ _ _ ht) ht'⟩
end GlobalTheory.FlagMod.FlagCover
