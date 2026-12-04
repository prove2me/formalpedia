-- Prove2me | solution 1 for GlobalTheory.ReframeCompare.combLinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:05:32.869243+00:00
-- url     : https://prove2.me/submissions/b1d94794-cffb-47d8-aa65-0a7fac1c8978

import Mathlib
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointFieldFromTestRing
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameChangeIntegralInvertibleMatrix
import Definitions.hex_c2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsCombAtGMulVec
import Definitions.hex_99.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TanLinOfCombLinear
import Theorems.hex_dd.hex_49.Thm_GlobalTheory_ReframeCompare_comb_comb
import Theorems.hex_2e.hex_90.Thm_GlobalTheory_ReframeCompare_isComb_iff
import Theorems.hex_c0.hex_af.Thm_GlobalTheory_ReframeCompare_isTan_iff
import Theorems.hex_6b.hex_85.Thm_GlobalTheory_ReframeCompare_epsScal_epsScal
import Theorems.hex_fd.hex_35.Thm_GlobalTheory_ReframeCompare_epsScal_one
import Theorems.hex_cf.hex_c8.Thm_GlobalTheory_ReframeCompare_epsScal_add
import Theorems.hex_e2.hex_c0.Thm_GlobalTheory_IntRebase_isComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {V R : Type} [CommRing V] [CommRing R] [Algebra V R] {G : Over (Sp V)} [GrpObj G]
namespace GlobalTheory.ReframeCompare
theorem _root_.solution : CombLinear := by
  intro V R _ _ _ G _ m v hv
  replace hv : ∀ i, epsScal G 0 (v i) = 1 := fun i => (isTan_iff _).1 (hv i)
  refine ⟨fun cf => ⟨_, (isComb_iff _ _ _).2 rfl, fun _ h => (isComb_iff _ _ _).1 h⟩, fun cf w hw => ?_, fun i => ?_,
    fun n M w hw b z hz => ?_⟩
  · rw [isTan_iff, (isComb_iff _ _ _).1 hw, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact (epsScal_epsScal _ _ _).trans (by rw [zero_mul, hv])
  · rw [isComb_iff, List.ofFn_eq_map, List.prod_map_eq_pow_single i _ fun j hj _ => by
      rw [Pi.single_eq_of_ne hj, hv], List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange i),
      pow_one, Pi.single_eq_same, epsScal_one]
  · rw [isComb_iff, (isComb_iff _ _ _).1 hz, funext fun j => (isComb_iff _ _ _).1 (hw j)]
    exact comb_comb (epsScal G) epsScal_epsScal epsScal_one epsScal_add v hv M b
end GlobalTheory.ReframeCompare
