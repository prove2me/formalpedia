-- Prove2me | Definitions.hex_10.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianActionColumnBase
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianActionColumnBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T17:22:38.165375+00:00
-- url     : https://prove2.me/theorems/104c8149-9d00-5fb8-8df5-c1a25f8d11ab
-- title:
--   Hermitian Action Column Base
-- statement:
--   Definitions and structural lemmas for Hermitian Action Column Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianActionColumnBase.lean

import Mathlib
import Definitions.hex_f0.hex_05.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PositionOneOfUnique
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SplitWeil GlobalTheory.LocFrame
open GlobalTheory.EmbChart (idem)
open GlobalTheory.StepData (LatFrame)
open GlobalTheory.RootEx (colE rowE)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (schT schM)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SrcHalfOne
open GlobalTheory.EmbChart (tensAt atPlace)
open GlobalTheory.AdelicU (splitProj compFin isCMExt_host)
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
variable (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v)
def plcC (y : Fv D.host.F v) : AE D := cA D (idem τ) * algebraMap (AF D.host.F) (AE D) (atPlace v y)
def plcW (y : Fv D.host.F v) : AE D := idem τ * algebraMap (AF D.host.F) (AE D) (atPlace v y)
theorem plcC_add (y y') : plcC τ (y + y') = plcC τ y + plcC τ y' := by
  rw [plcC, plcC, plcC, map_add, map_add, mul_add]
def plcCH : Fv D.host.F v →+ AE D := AddMonoidHom.mk' (plcC τ) (plcC_add τ)
section Frame
variable (V : HSp D) {ι : Type} [Fintype ι] [DecidableEq ι] (β : LatFrame (Fv D.host.F v) ι (Fin V.rank))
def rowL (y : Fin V.rank → D.host.E) : ι → Fv D.host.F v := (τ ∘ (star y ᵥ* V.gram)) ᵥ* cols β
def crd (x : Fin V.rank → D.host.E) : ι → Fv D.host.F v := what₂ β *ᵥ (τ ∘ x)
end Frame
section FJ
variable {V V₀ : HSp D} {σ : ℕ} (d : HypDec V V₀ (σ + 1)) {n : Type} [Fintype n] [DecidableEq n]
  {γ : LatFrame (Fv D.host.F v) n (Fin V₀.rank)} {β : LatFrame (Fv D.host.F v) (n ⊕ Fin (2 * (σ + 1))) (Fin V.rank)}
  {t : ℕ → Fv D.host.F v}
variable {τ}
open GlobalTheory.RootEx (colE rowE)
variable (hβ : IsScaled V V₀ τ d.i₀ (fourierJacobiVectors d) γ β t)
include hβ
end FJ
section Jac
variable {V V₀ L : HSp D} {σ : ℕ} (d : HypDec V V₀ (σ + 1)) (ζ : Fin L.rank → D.host.E)
end Jac
end GlobalTheory.SrcHalfOne


