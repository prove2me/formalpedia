-- Prove2me | Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T16:30:04.608513+00:00
-- url     : https://prove2.me/theorems/254ddaf7-ac51-5bfa-8683-fcdec62ee45e
-- title:
--   Eval MD
-- statement:
--   Definitions and structural lemmas for Eval MD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
section Alg
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰]
end Alg
section Cov
end Cov
end ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
namespace ReciprocityTheory.ChartRestriction.DS.Lap
open Matrix ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
universe u
def CapelliCovStatement : Prop :=
  ∀ (𝒰 : Type u) [Ring 𝒰] [Algebra ℂ 𝒰] (m : ℕ) (E : Fin (m + 1) → Fin (m + 1) → 𝒰)
    (g g' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (x : ℂ), Capelli.GlRelR E → g * g' = 1 →
    ∀ d c : Fin (m + 1),
      ((-1 : ℂ) ^ ((d : ℕ) + (c : ℕ))) •
          Capelli.cminor (fun a b => ∑ c', ∑ d', (g c' a * g' b d') • E c' d') d.succAbove c.succAbove x =
        ∑ d', ∑ c', (g' d d' * g c' c * (-1 : ℂ) ^ ((d' : ℕ) + (c' : ℕ))) •
          Capelli.cminor E d'.succAbove c'.succAbove x
section Frame
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
end Frame
end ReciprocityTheory.ChartRestriction.DS.Lap


