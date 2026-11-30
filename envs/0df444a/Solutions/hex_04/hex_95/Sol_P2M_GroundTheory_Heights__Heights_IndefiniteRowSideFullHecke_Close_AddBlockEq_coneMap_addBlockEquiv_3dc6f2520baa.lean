-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_coneMap_addBlockEquiv_3dc6f2520baa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:25.254373+00:00
-- url     : https://prove2.me/submissions/27c30990-d86d-4ef4-bbf9-0353bdbc3a86

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Theorems.hex_bb.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockEq_addBlockEquiv_genericPoint_632158e311df

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ mCoordIdeal mConeMap)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockEq
variable {P : ArithVariety n} (D : GroundTheory.Heights₂.Heights.AddBlockData P)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockEq
theorem _root_.solution (f : MvPolynomial (Coord D.extSizes) ℤ) :
    mConeMap (toIndefiniteRowSideFullHecke D).yPlus f =
      MvPolynomial.map (funFieldEquiv P : P.FunField →+* FunField P) (D.extMap f) := by
  change aeval (fun p : Coord D.extSizes ↦ C ((toIndefiniteRowSideFullHecke D).yPlus p) * X p.1) f = _
  induction f using MvPolynomial.induction_on with
  | C r => simp [GroundTheory.Heights₂.Heights.AddBlockData.extMap]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    simp [GroundTheory.Heights₂.Heights.AddBlockData.extMap, addBlockEquiv_genericPoint]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockEq
