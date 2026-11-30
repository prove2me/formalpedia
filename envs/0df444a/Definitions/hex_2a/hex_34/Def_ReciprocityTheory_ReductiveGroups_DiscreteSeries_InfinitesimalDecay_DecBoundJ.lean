-- Prove2me | Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T14:28:00.876165+00:00
-- url     : https://prove2.me/theorems/2a349c93-b424-5953-aad9-c6a921fa9ff1
-- title:
--   Dec Bound J
-- statement:
--   Definitions and structural lemmas for Dec Bound J, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/DecBoundJ.lean

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_4c.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedEmbeddingToM
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}
def wAct {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin n → Fin n → Module.End ℂ M) :
    List (Fin n × Fin n) → Module.End ℂ M
  | [] => 1
  | p :: w => E p.1 p.2 * wAct E w
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def NE {D : Submodule ℂ H} (E : Fin n → Fin n → Module.End ℂ D) (j : ℕ) (x : D) : ℝ :=
  ∑ l ∈ range (j + 1), ∑ w : Fin l → Fin n × Fin n, ‖((wAct E (List.ofFn w) x : D) : H)‖
def NT {D : Submodule ℂ H} (E : Fin n → Fin n → Module.End ℂ D) (j : ℕ) (f : Fin n → D) : ℝ :=
  ∑ c, NE E j (f c)
def dSW (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) : List (Matrix (Fin n) (Fin n) ℂ) → H → H
  | [], v => v
  | X :: w, v => dS σ X (dSW σ w v)
def nuJ (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (Ws : List (List (Matrix (Fin n) (Fin n) ℂ))) (v : H) : ℝ :=
  (Ws.map fun w => ‖dSW σ w v‖).sum
def DecBoundJ (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (m N : ℕ) : Prop :=
  ∃ (C : ℝ) (Ws : List (List (Matrix (Fin n) (Fin n) ℂ))),
    (∀ w ∈ Ws, w.length ≤ N ∧ ∀ X ∈ w, inG ε X) ∧
    ∀ u v : H, IsSmoothVecU ε σ u → IsSmoothVecU ε σ v → ∀ g ∈ UJset ε,
      Real.sqrt (S7.hs g) ^ m * ‖inner ℂ v (σ g u)‖ ≤ C * nuJ σ Ws u * nuJ σ Ws v
end ReciprocityTheory.ChartRestriction.DS.DecInf


