-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.entC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:44:43.927631+00:00
-- url     : https://prove2.me/submissions/fb943bb5-1e80-4f37-9f95-dcb3b636dfb1

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_b1.hex_2e.Thm_Formalism_MainNotions_OrbitPlaces_nEven
import Theorems.hex_fc.hex_61.Thm_Formalism_MainNotions_OrbitPlaces_nP_eq_one
import Theorems.hex_bc.hex_8c.Thm_Formalism_MainNotions_OrbitPlaces_card_Pl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution {X : Inst D L} {Dx : DivX D} {E : Ent D} {C6 C : ℝ}
    (ho : OrbitParityCond D) (hb : EvenConditionsAtC E Dx) (ha : OrbitsAddAtConjugate E) (hall : OrbitLetterBoundsAll C6 C) (hS : Shape D L X E) : EntriesAtC E Dx L C := by
  intro u μ w hL hc0 hh hX i hi Lc Lc'
  have h5 := ho.2 _ (D.what₂.places.resChar_prime w) hc0
  have := ha _ h5 (nP_eq_one hc0 hh) u i hi
    (fun z => product_zeroth_first_parts.rho (D.what₂.places.resChar w) * E.size u i z -
      C * ((D.R.N i : ℝ) * D.R.N (i + 1) * (Real.logb (D.what₂.places.resChar w) (L.sc.a ^ 2) + 1)))
    (fun z Th hTh => hall.2 (oneLoc E _ h5 u i z Th) hTh (L.sc.a ^ 2)
      ⟨le_trans hX (le_trans hS.xa.1 (by nlinarith [hS.xa.2])), hS.sizeA u i hi z⟩) _ (hb.1 u μ w hL hc0 hh i hi (nEven D i) Lc Lc')
  have e : (∑ z : Pl D, (product_zeroth_first_parts.rho (D.what₂.places.resChar w) * E.size u i z -
      C * ((D.R.N i : ℝ) * D.R.N (i + 1) * (Real.logb (D.what₂.places.resChar w) (L.sc.a ^ 2) + 1)))) =
      product_zeroth_first_parts.rho (D.what₂.places.resChar w) * (∑ z : Pl D, E.size u i z) -
        C * ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1) * (Real.logb (D.what₂.places.resChar w) (L.sc.a ^ 2) + 1)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Pl]
    ring
  rw [e] at this
  exact this
end Formalism.MainNotions.OrbitPlaces
