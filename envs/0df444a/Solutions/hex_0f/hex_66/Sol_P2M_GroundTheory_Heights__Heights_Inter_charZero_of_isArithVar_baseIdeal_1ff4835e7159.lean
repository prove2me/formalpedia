-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_charZero_of_isArithVar_baseIdeal_1ff4835e7159
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:02:16.850038+00:00
-- url     : https://prove2.me/submissions/38db2565-6725-40cc-a67f-281226ca19f3

import Mathlib
import Definitions.hex_bb.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StBaseRatioBasis
import Definitions.hex_09.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StChartDetRatio
import Definitions.hex_56.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StChartDualRational
import Definitions.hex_57.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StWWRatioBasis
import Definitions.hex_e9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StDiagRatioBasis
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_b4.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PWWArithVar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
namespace GroundTheory.Heights₂.Heights.Inter
theorem _root_.solution {Ω : Type} [Field Ω] {ι : Type} [Fintype ι] {x : ι → Ω} {D : ℕ}
    (h : IsArithVar (T.baseIdeal x) D) : CharZero Ω := by
  refine charZero_of_inj_zero fun n hn => ?_
  have hmem : ((n : ℤ) : ℤ) ∈ (T.baseIdeal x).comap (C : ℤ →+* MRing (fun _ : Unit => ι)) := by
    rw [Ideal.mem_comap, T.baseIdeal, RingHom.mem_ker, T.multiConeMap, eval₂Hom_C, eq_intCast,
      Int.cast_natCast, ← map_natCast (C : Ω →+* MvPolynomial Unit Ω), hn, map_zero]
  rw [h.2.2.1] at hmem
  exact_mod_cast (Ideal.mem_bot).1 hmem
end GroundTheory.Heights₂.Heights.Inter
