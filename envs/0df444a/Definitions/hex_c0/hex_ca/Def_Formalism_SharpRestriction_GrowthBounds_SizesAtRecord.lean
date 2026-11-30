-- Prove2me | Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
-- name    : Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:18:01.670633+00:00
-- url     : https://prove2.me/theorems/c0ca1ce3-e1c4-48af-a13d-9ef10f21a0cd
-- title:
--   Sizes At Record
-- statement:
--   Definitions and structural lemmas for Sizes At Record, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SizesAtRecord.lean

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
namespace Formalism.MainNotions.G.Joints
def NumII (D : D7) (L : SizeData₂ D) (K : Consts) (p n' N : ℕ) : Prop :=
    N1 L.sc ^ 2 ≤ rG L.sc * N ∧
    (rG L.sc : ℝ) ≤ L.sc.x ^ Scale.A ∧
    (D.R.k : ℝ) ^ 2 * L.sc.x ^ (3 * Scale.A) ≤ (p : ℝ) ^ ((L1 D L.sc p : ℤ) - 1) ∧
    256 * (D.R.k : ℝ) ^ 2 * (N : ℝ) * (L.sc.x ^ Scale.A) ^ 2 ≤
      (D.R.k : ℝ) ^ 2 * L.sc.x ^ (3 * Scale.A) ∧
    N1 L.sc + 2 * rG L.sc + rG L.sc ≤ D.R.k ∧
    K.kII' * (N1 L.sc : ℝ) ^ 2 * Real.log L.sc.a ≤ D.R.k ∧
    K.szII * (D.R.k : ℝ) ^ 3 * (rG L.sc : ℝ) ^ 2 * (N : ℝ) * Qp L.sc p ^ 5 *
        ((8 * ((DIIf K L p n' : ℝ) + 1)) +
          ((rG L.sc : ℝ) * (N : ℝ) * c0num L +
            2 * (rG L.sc : ℝ) * ((n' : ℕ) : ℝ) * cG L)) *
        L.sc.x ^ Scale.A ≤ L.sc.a - cG L
end Formalism.MainNotions.G.Joints
end


