-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_fe_lift_148928841f0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:18.429602+00:00
-- url     : https://prove2.me/submissions/e15ec97d-2d8d-419a-b027-59f9f64ebe4c

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {P A B C : Type} [CommRing P] [CommRing A] [CommRing B] [CommRing C]
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (t : P →+* A) (ht : t.FormallyEtale) (π : B →+* C) (hπ : Function.Surjective π)
    (hn : IsNilpotent (RingHom.ker π)) (u : P →+* B) (f : A →+* C) (h : f.comp t = π.comp u) :
    ∃ g : A →+* B, g.comp t = u ∧ π.comp g = f := by
  letI := t.toAlgebra
  letI : Algebra P C := (π.comp u).toAlgebra
  letI : Algebra P B := u.toAlgebra
  haveI : Algebra.FormallyEtale P A := ht
  let fA : A →ₐ[P] C := { f with commutes' := fun r => RingHom.congr_fun h r }
  let πA : B →ₐ[P] C := { π with commutes' := fun r => rfl }
  let g := Algebra.FormallySmooth.liftOfSurjective fA πA hπ hn
  refine ⟨g.toRingHom, ?_, ?_⟩
  · ext r
    exact g.commutes r
  · ext x
    exact Algebra.FormallySmooth.liftOfSurjective_apply fA πA hπ hn x
end FubiniStudyChowHeightFormula₂.Adr
