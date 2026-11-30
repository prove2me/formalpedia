-- Prove2me | Definitions.hex_9e.hex_0b.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
-- name    : Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LocalBoundElevenComparison
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T10:17:49.457106+00:00
-- url     : https://prove2.me/theorems/9e0b3408-a4ea-4c34-866d-253e42ae1395
-- title:
--   Local Bound Eleven Comparison
-- statement:
--   Definitions and structural lemmas for Local Bound Eleven Comparison, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LocalBoundElevenComparison.lean

import Definitions.hex_13.hex_b7.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_UniformBoundAllData
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
import Definitions.hex_de.hex_b1.Def_Formalism_GaussJetBounds_OneLetterGaussJets_GainDominatesOddLevelSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.MainNotions.product_zeroth_first_parts
open Formalism.BasicNotions
def Loc.Cor2 (L : Loc) (C6 Cd : ℝ) : Prop :=
  ∀ a : ℝ, L.HidaSetting a →
    ∀ (k : ℕ) (w E : ZMod L.d → ℝ), 3 ≤ k → (∀ s, 0 < w s) →
      (∀ s, 0 ≤ E s ∧ E s ≤ 4 * w s) →
      (∀ s, s ∉ L.TT → (L.Dl s : ℝ) = ((k : ℝ) - 1) * w s + E s) →
      (∀ s, s ∈ L.TT → (L.Dl s : ℝ) = ((k : ℝ) - 1) * w s - 2 * w s + E s) →
      KvalGe L.N0 L.N1 L.l L.nu L.Th
        ((∑ s ∈ L.TT, L.baseTerm s) + lpF L.l L.d (fun s => ((k : ℝ) - 1) * w s) -
          C6 * (∑ s, w s) / (L.l : ℝ) - gam L.l * (∑ s ∈ L.TT, (L.Wc s : ℝ)) -
          Cd * ((L.d : ℝ) * L.N0 * L.N1 * (Real.logb L.l a + 1)))
def SplitConstantsUniformBound (C6 Cd : ℝ) : Prop :=
  (∀ L : Loc, L.AdmB → L.ThmA Cd ∧ L.Cor2 C6 Cd) ∧ ∀ L : Loc1, L.AdmB → L.ThmOne Cd
end Formalism.MainNotions.product_zeroth_first_parts
namespace Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
open Formalism.MainNotions Formalism.DworkPowerSeriesWeights Formalism.IncomingBounds Formalism.MainNotions.DIV.Bridge.OneLetterJetKernel
end Formalism.MainNotions.DIV.Bridge.DworkPowerSeriesWeights
end


