-- Prove2me | Definitions.hex_55.hex_09.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicStd_5290b2009c8cdb6e
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicStd_5290b2009c8cdb6e
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:13:29.02002+00:00
-- url     : https://prove2.me/theorems/55094ef9-4aff-544e-a4ad-2f195015926e
-- title:
--   Siegel Weil Anisotropic Std
-- statement:
--   Definitions and structural lemmas for Siegel Weil Anisotropic Std, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/SiegelWeilAnisotropicStd.lean

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Published
open GlobalTheory.StdUnn
def SiegelWeilAnisotropicStd : Prop :=
  ∀ (D : D7) (n : ℕ) (V : HSp D), 1 ≤ n → 1 ≤ V.rank → IsAniso V →
  ∀ ψ : AddChar (AF D.host.F) ℂ, IsCharAF D.host.F ψ →
  ∀ χ : (AE D)ˣ →* Circle, IsHeckeChar D χ → ResEta D χ V.rank →
  ∀ θ : InfFam D, IsInfFam θ →
  ∀ (μ : Measure (Mx D V.rank n)) (𝓕 : Set (Mx D V.rank n)), IsCovolOne (ratMx D V.rank n) μ 𝓕 →
  ∀ ω : G D n →* Module.End ℂ (schwartzA θ V.rank n), IsWeilSch ψ χ θ V μ ω →
  ∀ H : G D n → ℝ≥0, IsHeight H →
  ∀ ν : Measure (GA D V), ν.IsHaarMeasure →
  ∀ Φ : schwartzA θ V.rank n, RegSch.KFin ω Φ →
    ∀ g, HolValueAt (fun z => Eis.cosetSum (P D n) (GF D n) (sect ω H Φ z) g) (s0 V n)
      ((if n < V.rank then 1 else 2 : ℂ) * thetaInt ω ν Φ g)
end GlobalTheory.Published
end


