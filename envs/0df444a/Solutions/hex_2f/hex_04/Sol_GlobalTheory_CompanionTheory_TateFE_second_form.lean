-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateFE.second_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:05.068946+00:00
-- url     : https://prove2.me/submissions/18071832-de9f-4138-8c9f-511a6bcfacd2

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Theorems.hex_ac.hex_35.Thm_GlobalTheory_CompanionTheory_TateFE_first_form
import Theorems.hex_b7.hex_3c.Thm_GroundTheory_LocalField_localFourier_localFourier_selfDual
import Theorems.hex_aa.hex_65.Thm_GroundTheory_LocalField_localFourier_mem_schwartzBruhat
import Theorems.hex_ce.hex_42.Thm_GroundTheory_LocalField_localZeta_comp_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateFE
namespace GlobalTheory.CompanionTheory.TateFE
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    {ψ : AddChar F Circle} (hψ : IsStd ψ) {χ : Fˣ →* ℂˣ} (hχ : IsUnit1 χ)
    {f : F → ℂ} (hf : f ∈ schwartzBruhat F) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    localZeta f χ⁻¹ (1 - s) =
      ((χ (-1) : ℂˣ) : ℂ) * gam ψ χ s * localZeta (localFourier (selfDualMeasure ψ) ψ f) χ s := by
  have hc := hψ.1
  have hn := hψ.2.1
  set T := localFourier (selfDualMeasure ψ) ψ with hT
  have m1 : T f ∈ schwartzBruhat F := localFourier_mem_schwartzBruhat (selfDualMeasure ψ) hc hn hf
  have m2 : T (T f) ∈ schwartzBruhat F := localFourier_mem_schwartzBruhat (selfDualMeasure ψ) hc hn m1
  have m3 : T (T (T f)) ∈ schwartzBruhat F :=
    localFourier_mem_schwartzBruhat (selfDualMeasure ψ) hc hn m2
  have e1 : T (T (T f)) = fun x => T f (-x) :=
    funext fun x => localFourier_localFourier_selfDual hc hn m1 x
  have e2 : T (T (T (T f))) = f := funext fun x => by
    have a1 : T (T (T (T f))) x = T (T f) (-x) := localFourier_localFourier_selfDual hc hn m2 x
    have a2 : T (T f) (-x) = f (- -x) := localFourier_localFourier_selfDual hc hn hf (-x)
    rw [a1, a2, neg_neg]
  have key := first_form hψ hχ m3 h0 h1
  rw [← hT, e2, e1, localZeta_comp_neg] at key
  rw [key]
  ring
end GlobalTheory.CompanionTheory.TateFE
