-- Prove2me | solution 1 for GlobalTheory.LiftScalarTest.scal_of_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:21:01.414872+00:00
-- url     : https://prove2.me/submissions/23cae36e-4650-43b6-99c4-a00863cae5a9

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_f8.hex_43.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_CarriesOfKilled
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.LiftScalarTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.LiftScalarTest
theorem _root_.solution {M C : Type} [AddCommGroup M] [Module ℂ M] (f : M → M) (h0 : f 0 = 0) (P : C → Submodule ℂ M) (k : C → Prop)
    (h1 : ∀ c c', k c → k c' → P c = P c') (hA : ∀ c, P c ≠ ⊥ → ∃ l : ℝ, ∀ x ∈ P c, f x = (l : ℂ) • x) :
    ∃ l : ℝ, ∀ x ∈ ⨆ (c : C) (_ : k c), P c, f x = (l : ℂ) • x := by
  by_cases hc : ∃ c, k c ∧ P c ≠ ⊥
  · obtain ⟨c, hc, hn⟩ := hc
    obtain ⟨z, hz⟩ := hA c hn
    have hle : ⨆ (c : C) (_ : k c), P c ≤ P c := iSup₂_le fun c' hc' => (h1 c' c hc' hc).le
    exact ⟨z, fun x hx => hz x (hle hx)⟩
  · refine ⟨0, fun x hx => ?_⟩
    have hle : ⨆ (c : C) (_ : k c), P c ≤ ⊥ := iSup₂_le fun c' hc' => by
      by_contra hn
      exact hc ⟨c', hc', fun e => hn e.le⟩
    rw [(Submodule.mem_bot ℂ).1 (hle hx), h0, smul_zero]
end GlobalTheory.LiftScalarTest
