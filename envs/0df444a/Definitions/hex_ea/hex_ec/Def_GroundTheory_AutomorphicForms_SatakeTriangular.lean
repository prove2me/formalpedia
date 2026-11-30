-- Prove2me | Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
-- name    : GroundTheory_AutomorphicForms_SatakeTriangular
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:25:10.519299+00:00
-- url     : https://prove2.me/theorems/eaec2eea-5125-5d16-8c4c-213259701964
-- title:
--   Satake Triangular
-- statement:
--   Definitions and structural lemmas for Satake Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
namespace Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
def DomLE (l ν : Fin n → ℤ) : Prop :=
  (∀ m (hm : m ≤ n), tailSum ν hm ≤ tailSum l hm) ∧ ∑ i, l i = ∑ i, ν i
def defect (ν : Fin n → ℤ) : ℤ :=
  ∑ m : Fin (n + 1), (((m : ℕ) : ℤ) * ∑ i, ν i - n * tailSum ν (Nat.lt_succ_iff.1 m.2))
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
end Spherical
end GroundTheory.Automorphic


