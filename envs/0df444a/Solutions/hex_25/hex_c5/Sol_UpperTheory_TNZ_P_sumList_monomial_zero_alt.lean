-- Prove2me | solution 1 for UpperTheory.TNZ.P_sumList.monomial_zero_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T10:00:05.0277+00:00
-- url     : https://prove2.me/submissions/a14fd838-dfa4-4ee3-afcf-f6ecc80299e4

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_e5.hex_90.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSumList

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.P_sumList
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace UpperTheory.TNZ.P_sumList
theorem _root_.solution : (WD.lpZero h).mono0 := by
  rw [WD.lpZero, WD.monodromyZero_ofWeilDeligneRepClass_iff, WDRep.diag_N]
end UpperTheory.TNZ.P_sumList
