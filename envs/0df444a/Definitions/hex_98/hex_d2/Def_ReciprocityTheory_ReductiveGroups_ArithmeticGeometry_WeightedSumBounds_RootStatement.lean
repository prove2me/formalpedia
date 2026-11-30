-- Prove2me | Definitions.hex_98.hex_d2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_RootStatement
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_RootStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T17:08:16.941608+00:00
-- url     : https://prove2.me/theorems/98d26220-6be5-4cbb-9320-0abbb739d840
-- title:
--   Root Statement
-- statement:
--   Definitions and structural lemmas for Root Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/WeightedSumBounds/RootStatement.lean

import Mathlib
import Definitions.hex_ba.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TypicalCurveStructureConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.ChartRestriction.G.Sh
open MvPowerSeries ReciprocityTheory.PGsh
noncomputable section
def RootStatement : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
    p.Prime → v (p : C) = 1 → ∀ (d h m : ℕ) (ty : Fin d → ZMod h) (i : ZMod h) (G : LogFGL v d)
      (γ : Fin m → Fin d → PowerSeries C), (∀ u, IsCurve v (γ u)) →
      (∀ u, G.IsOfType p ty i (γ u)) → ∀ (n j : ℕ), 1 ≤ n →
      ∀ (V : Type) [AddCommGroup V] [Module C V] (La : (Fin d → C) →ₗ[C] V),
        Module.finrank C (Submodule.span C (Set.range fun u => La (G.lc p (γ u) n))) ≤ j →
        ∃ x : Matrix (Fin m) (Fin m) C, (∀ w u, IsIntV v (x w u)) ∧ v x.det = 0 ∧
          let γ' : Fin m → Fin d → PowerSeries C :=
            fun w => G.sumF fun u => rescaleCurve (x w u) (γ u)
          (∀ w, tangent (γ' w) = ∑ u, x w u • tangent (γ u)) ∧
          (∀ w, G.IsOfType p ty i (γ' w)) ∧
          ∀ w : Fin m, j ≤ w.val → La (G.lc p (γ' w) n) = 0
def LowAStatement : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ),
    p.Prime → 3 ≤ p → v (p : C) = 1 → ∀ (d h : ℕ), 0 < h → Even h →
      ∀ (ty : Fin d → ZMod h) (G : LogFGL v d), MuAction G p h ty → ∀ (j K : ℕ),
        (∀ i : ZMod h, Odd i.val → (Finset.univ.filter fun a => ty a = i).card ≤ j) →
        ∃ (γ : Fin d → Fin d → PowerSeries C) (dp : Fin d → ℤ), IsBasis G p ty γ ∧
          (∀ a, -1 ≤ dp a ∧ dp a ≤ K) ∧ (∀ a, Odd (ty a).val → dp a = -1) ∧
          (∀ i : ZMod h, Even i.val →
            (Finset.univ.filter fun a => ty a = i ∧ dp a < K).card ≤ (K + 1) * j) ∧
          ∀ a, 0 ≤ dp a → G.lc p (γ a) 1 = 0 ∧
            G.lc p (γ a) 2 ∈ Submodule.span C
              (Set.range fun b : {b // dp a - 1 ≤ dp b} => tangent (γ b.1))
end
end ReciprocityTheory.ChartRestriction.G.Sh


