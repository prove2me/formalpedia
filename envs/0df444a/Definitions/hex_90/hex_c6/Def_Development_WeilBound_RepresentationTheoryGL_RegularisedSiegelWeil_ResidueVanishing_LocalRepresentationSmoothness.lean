-- Prove2me | Definitions.hex_90.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_LocalRepresentationSmoothness
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_LocalRepresentationSmoothness
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T08:32:25.450487+00:00
-- url     : https://prove2.me/theorems/90c6e0f0-17a9-5d3f-8944-554e4317f4c9
-- title:
--   Local Representation Smoothness
-- statement:
--   Definitions and structural lemmas for Local Representation Smoothness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ResidueVanishing/LocalRepresentationSmoothness.lean

import Definitions.hex_96.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Leaves
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Eis
open GlobalTheory.StdUnn PositivityTheory.Rg.Rsw
open Filter Topology Set Metric
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation
variable {D : D7} (V : HSp D) (Φ : ℂ → GA D (dblSp V) → ℂ) (d : Polynomial ℂ)
def Ek (z : ℂ) (g : GA D (dblSp V)) : ℂ := limUnder (𝓝[≠] z) fun u => d.eval u * eisCont V Φ u g
def LocRep (z : ℂ) : Prop :=
  ∃ (W : Set ℂ) (F : ℂ → GA D (dblSp V) → ℂ) (c : ℂ), IsOpen W ∧ z ∈ W ∧ (∀ g, DifferentiableOn ℂ (F · g) W) ∧
    ContinuousOn (fun y : ℂ × GA D (dblSp V) => F y.1 y.2) (W ×ˢ univ) ∧
    ∀ u ∈ W, u ≠ c → ∀ g, F u g = d.eval u * eisCont V Φ u g
variable {V Φ d}
end PositivityTheory.Rg.Rsw.Kplug.FormalGroupLawNegation
namespace PositivityTheory.Rg.Rsw.Kplug
open FormalGroupLawNegation
end PositivityTheory.Rg.Rsw.Kplug
end


