-- Prove2me | solution 1 for Formalism.L2.Col.conj_sqrt_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:33:03.184994+00:00
-- url     : https://prove2.me/submissions/f844811a-07af-4ec1-8ada-cf9d5815209e

import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_99.hex_af.Def_Formalism_LocalToGlobal_Divisibility_CoeffLemmas
import Definitions.hex_09.hex_80.Def_Formalism_LocalToGlobal_UnitaryNorms_Lemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_40.hex_e0.Def_Formalism_LocalToGlobal_Columns_BaseInst
import Theorems.hex_2d.hex_5f.Thm_Formalism_L2_DIV_conj_ne_of_sq_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Host Formalism.L2.DIV
variable (d : ℕ) (ι : Qb →+* ℂ) (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hE : KQ d ≤ LL)
namespace Formalism.L2.Col
theorem _root_.solution {d : ℕ} (hd : 0 < d) {w : Qb} (hw : w ∈ sqrts (-(d : ℤ))) : conjQb ι w ≠ w := by
  have hw2 : w ^ 2 = ((-(d : ℤ) : ℤ) : Qb) := hw
  have hneg : (-(d : ℝ)) < 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hιw : (ι w) ^ 2 = ((-(d : ℝ) : ℝ) : ℂ) := by
    rw [← map_pow, hw2, map_intCast]; push_cast; ring
  intro h
  apply conj_ne_of_sq_neg hneg hιw
  rw [← conjQb_spec, h]
end Formalism.L2.Col
