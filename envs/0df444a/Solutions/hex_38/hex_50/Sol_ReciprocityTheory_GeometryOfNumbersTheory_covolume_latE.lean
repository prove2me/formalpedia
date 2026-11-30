-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.covolume_latE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:06:34.788712+00:00
-- url     : https://prove2.me/submissions/75241f39-9cdb-41c9-b5ab-97b427567eb6

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA
import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Theorems.hex_48.hex_fb.Thm_ReciprocityTheory_GeometryOfNumbersTheory_relIndex_lat
import Theorems.hex_5d.hex_b5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_relIndex_ne_zero
import Theorems.hex_bf.hex_8d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_covol_div_covol_eq_relIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution {E : Submodule (𝓞 K) V} (hE : E.FG) {r : ℕ} {v : Fin r → V}
    (hv : IsFrame K E v) :
    haveI := discrete_latE hE hv; haveI := isZLattice_latE hE hv
    ZLattice.covolume (latE hv.2.1 E) = ZLattice.covolume (lat0 K r) /
      ((Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex E.toAddSubgroup : ℝ) := by
  haveI := discrete_latE hE hv; haveI := isZLattice_latE hE hv
  have h := covol_div_covol_eq_relIndex volume (lat0 K r) (latE hv.2.1 E) (standardLattice_le_frameLattice hv)
  rw [relIndex_lat hv] at h
  have hn : ((Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex E.toAddSubgroup : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hv.relIndex_ne_zero hE)
  have hpos := ZLattice.covolume_pos (latE hv.2.1 E) volume
  rw [← h, div_div_cancel₀ (ZLattice.covolume_pos _ _).ne']
end ReciprocityTheory.GeometryOfNumbersTheory
