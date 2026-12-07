-- Prove2me | Definitions.hex_99.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LApproxIdS
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LApproxIdS
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:51:19.136007+00:00
-- url     : https://prove2.me/theorems/9916f538-42c7-5504-98a2-0f5ae0bafbad
-- title:
--   LApprox Id S
-- statement:
--   Definitions and structural lemmas for LApprox Id S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LApproxIdS.lean

import Definitions.hex_81.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LApproxIdA
import Definitions.hex_a3.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanHaarScalingNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
namespace PositivityTheory.Rg.Rsw.L.LApproxId
abbrev fixE {F : Type} [Field F] [NumberField F] (ε : AF F) : AddSubgroup (AF F) := fixS (AddMonoidHom.mulLeft ε)
open Classical in

def IsIdF {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F) : Prop :=
  fstA F ε = 1 ∧ ∀ v, (sndA F ε) v = if v ∈ S then 1 else 0
def OneD : Prop := ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F), IsIdF S ε → ∀ ν : Measure (fixE ε), ν.IsAddHaarMeasure →
  ∃ (g : ℕ → fixE ε → ℂ) (G : ℕ → AF F → ℝ) (Sp : ℕ → Set (AF F)),
    (∀ k, Integrable (g k) ν ∧ (∀ h, ‖g k h‖ ≤ 1) ∧ ∀ s, 0 ≤ G k s ∧ ∫ h, g k h * ψ (h.1 * s) ∂ν = G k s) ∧
    (∀ h, Tendsto (fun k => g k h) atTop (𝓝 1)) ∧
    (∀ k s, G k s ≠ 0 → -(ε * s) ∈ Sp k) ∧ Tendsto Sp atTop (𝓝 (0 : AF F)).smallSets
end PositivityTheory.Rg.Rsw.L.LApproxId
end


