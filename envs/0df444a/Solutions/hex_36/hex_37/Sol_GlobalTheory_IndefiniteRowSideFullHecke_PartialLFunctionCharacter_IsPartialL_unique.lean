-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter.IsPartialL.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:55:20.961219+00:00
-- url     : https://prove2.me/submissions/1191ac1e-f207-4876-a73b-29d5c8a81388

import Mathlib
import Definitions.hex_c0.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NotRootUnity
import Definitions.hex_e2.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PartialLFunctionCharacter
import Theorems.hex_7f.hex_77.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PartialLFunctionCharacter_IsPartialL_eq_lPartial
import Theorems.hex_66.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PartialLFunctionCharacter_eq_of_eqOn_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter
namespace IsPartialL
theorem _root_.solution {S : Finset (HeightOneSpectrum (𝓞 D.host.F))} {χ : (AE D)ˣ →* Circle} {Λ Λ' : ℂ → ℂ}
    (h : IsPartialL S χ Λ) (h' : IsPartialL S χ Λ') : Λ = Λ' :=
  eq_of_eqOn_re h.1 h'.1 fun _ hs => (h.eq_lPartial hs).trans (h'.eq_lPartial hs).symm
end IsPartialL
end GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter
