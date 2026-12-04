-- Prove2me | Definitions.hex_d8.hex_d9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_RegularClassTraces_RegClassFin
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_RegularClassTraces_RegClassFin
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T15:56:39.445771+00:00
-- url     : https://prove2.me/theorems/d8d9b16f-3bba-5a0f-8df5-77f2ed020324
-- title:
--   Reg Class Fin
-- statement:
--   Definitions and structural lemmas for Reg Class Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/RegularClassTraces/RegClassFin.lean

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.Chamber GlobalTheory.AdelicU GlobalTheory.TruncKer GlobalTheory.Orb
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace MainStatements.RegularCuspidalTrace
def IsCuspFn {D : D7} {V : HSp D} (f : GA D V → ℂ) : Prop :=
  ∀ 𝔉 : IsoFlag V, 𝔉.Proper → GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing.UnipIntegralsVanish 𝔉 f
def RegClassInt : Prop :=
  ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] (f : GA D V → ℂ), f ∈ CcGA V → IsCuspFn f →
    ∀ γ : GF V, IsRegSS γ.1.1 →
      Integrable (descend (GQ V) (GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt.classKernel (GQ V) (rat V γ) f)) (autMeasure V μ)
def RegClassFin : Prop :=
  ∀ (D : D7) (V : HSp D) (f : GA D V → ℂ), f ∈ CcGA V →
    {𝔬 : Set (GF V) | (∃ γ : GF V, IsRegSS γ.1.1 ∧ 𝔬 = {δ | IsConj γ δ}) ∧
      ∃ (x : GA D V) (δ : GF V), δ ∈ 𝔬 ∧ f (x⁻¹ * rat V δ * x) ≠ 0}.Finite
def RegClassWO : Prop :=
  ∀ (D : D7) (V : HSp D) (Φ : WittFrame V) (L : _) (a : _), Φ.IsGood D.sp.cm L a →
    ∀ (μ : Measure (GA D V)) [μ.IsHaarMeasure], ∀ f ∈ CcGA V, IsCuspFn f → ∀ γ : GF V, IsRegSS γ.1.1 →
      ∀ P, IsMinLevi Φ γ P → P ≠ ∅ →
      ∀ (dt : Measure (cent (rat V γ))) [dt.IsHaarMeasure], ∃ c : ℝ, ∀ T, Regular c T →
        ∫ q, descend (GQ V) (kT Φ (levelAll D.sp.cm.sig V.gram L a) {δ | IsConj γ δ} f T) q ∂autMeasure V μ =
          volA Φ (levelAll D.sp.cm.sig V.gram L a) (aP P) (cent (rat V γ)) dt *
            wOrbInt (cent (rat V γ)) dt μ (rat V γ)
              (fun x => weight Φ (levelAll D.sp.cm.sig V.gram L a) (aP P) T x) f
end MainStatements.RegularCuspidalTrace
end


