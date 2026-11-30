-- Prove2me | Definitions.hex_6e.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefWeightedG
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefWeightedG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T16:45:20.044343+00:00
-- url     : https://prove2.me/theorems/6ee90f58-f00d-5222-8140-5c00745f44ef
-- title:
--   Coef Weighted G
-- statement:
--   Definitions and structural lemmas for Coef Weighted G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/CoefWeightedG.lean

import Definitions.hex_97.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefIntVG
import Definitions.hex_57.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefIntCpt
import Definitions.hex_ba.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefDec
import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
def CoefWeightedG : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsHCParam lam →
    Formalism.MainNotions.S.IsDS ε lam σ → ∀ w : H, Formalism.MainNotions.S.IsLowUnit ε lam σ w → ∀ h : ℝ, Formalism.QuantumDeterminants.GapAtLeast ε lam h →
    1000 * (n : ℝ) ^ 2 * ((Finset.univ.filter fun i => ε i = false).card : ℝ) < h → ∀ N : ℝ, 0 ≤ N →
    N ≤ 4 * (n : ℝ) ^ 2 * Real.sqrt (2 * ((Finset.univ.filter fun i => ε i = false).card : ℝ)) →
    ∫⁻ g : Formalism.REAL.UJ ε, ‖⟪w, σ (Formalism.MainNotions.S.uMat g) w⟫_ℂ‖ₑ *
        ENNReal.ofReal (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Formalism.MainNotions.S.uMat g)‖ ^ N) ∂(Formalism.REAL.muG ε) < ⊤
end ReciprocityTheory.ChartRestriction.DS


