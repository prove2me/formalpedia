-- Prove2me | Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
-- name    : ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:57:19.547073+00:00
-- url     : https://prove2.me/theorems/baeb5558-09a0-5e38-8dba-96deb1f5c667
-- title:
--   Unif Int
-- statement:
--   Definitions and structural lemmas for Unif Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/UnifInt.lean

import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
def UnifRestrictStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas (e + 1) X) (Θ L : LocPot X) (s : X → X → ℂ) {n : ℕ} (m : Fin n → ℕ)
    (W : Fin n → Set X), IsPotential A Θ → IsPosPot A Θ → IsPotential A L → IsSection A L s →
    ∀ (L' : LocPot X) (v : X → X → ℂ) (Dg : Set X), IsPotential A L' → IsSection A L' v →
      IsSNC A L' v ![1] ![Dg] →
      IsSNC A (L + L') (fun x y => s x y * v x y) (Fin.snoc m 1) (Fin.snoc W Dg) →
      ∃ (B : FinHolAtlas e Dg) (hB : HoloMap B A Subtype.val) (n' : ℕ) (m' : Fin n' → ℕ)
        (W' : Fin n' → Set Dg),
        IsPotential B (Θ.pullback Subtype.val hB.1) ∧ IsPosPot B (Θ.pullback Subtype.val hB.1) ∧
          IsSNC B (L.pullback Subtype.val hB.1) (fun x y => s x.1 y.1) m' W'
def UnifExpandStatement : Prop :=
  ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas (e + 1) X) (L' : LocPot X) (v : X → X → ℂ) (Dg : Set X)
    (B : FinHolAtlas e Dg), IsPotential A L' → IsSection A L' v → IsSNC A L' v ![1] ![Dg] →
    HoloMap B A Subtype.val → ∀ (P : LocPot X) (u : X → ℝ) (Φ : Fin e → LocPot X),
      IsPotential A P → A.Smooth u → (∀ i, IsPotential A (Φ i)) →
        mInt A (Fin.cons (P + LocPot.ofFun u) Φ) (fun y => -logNormSec L' v y) =
          mInt A (Fin.cons P Φ) (fun y => -logNormSec L' v y) -
            mInt B (fun i => (Φ i).pullback Subtype.val continuous_subtype_val) (u ∘ Subtype.val) +
            mInt A (Fin.cons L' Φ) u
end
end ReciprocityTheory.AnForm.P


