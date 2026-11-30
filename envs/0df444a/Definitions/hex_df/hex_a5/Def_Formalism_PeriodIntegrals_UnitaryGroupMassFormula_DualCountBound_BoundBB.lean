-- Prove2me | Definitions.hex_df.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_BoundBB
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_BoundBB
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T22:32:05.651768+00:00
-- url     : https://prove2.me/theorems/dfa54602-775e-5047-b50c-c3137737f310
-- title:
--   Bound BB
-- statement:
--   Definitions and structural lemmas for Bound BB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/BoundBB.lean

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
namespace PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
def PowQ : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F], IsNonarchimedeanLocalField F →
    ∀ (N : Type) [AddCommGroup N] [Module 𝒪[F] N], Finite N → ∃ i : ℕ, Nat.card N = qF F ^ i
def FinBB (k r : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E), M.OK →
    ∀ (V : Type) [AddCommGroup V] [Module E V] (H : HermSp M V),
      Module.finrank E V = k + 2 * r + 1 → 4 * r + 7 ≤ k →
      ∀ P : FPair H r, P.RelG (theta M) → (∃ (d : Datum P) (t : Term V M r), IsTermOver P d t) → ¬ P.PrimeTo →
        StepHp P → ∀ (d : Datum P) (t : Term V M r), IsTermOver P d t →
          Finite (BB H t)
def BoundBB (k r : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E), M.OK →
    ∀ (V : Type) [AddCommGroup V] [Module E V] (H : HermSp M V),
      Module.finrank E V = k + 2 * r + 1 → 4 * r + 7 ≤ k →
      ∀ P : FPair H r, P.RelG (theta M) → (∃ (d : Datum P) (t : Term V M r), IsTermOver P d t) → ¬ P.PrimeTo →
        StepHp P → ∀ (d : Datum P) (t : Term V M r), IsTermOver P d t →
          Finite (BB H t) → (be H t : ℝ) ≤ P.Hp
end PI.NGStepBBW


