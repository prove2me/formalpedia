-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Desc.SLT.Bi.relIndex_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:41:21.112962+00:00
-- url     : https://prove2.me/submissions/077f71fd-e26b-4ca0-a44e-810ae5b9c106

import Definitions.hex_66.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_OneAddMemZeroLattice
import Definitions.hex_80.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_DtExistsScaleFin
import Definitions.hex_6d.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_RelIndexLatConj
import Theorems.hex_81.hex_12.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_Lat_eq_map
import Theorems.hex_8a.hex_83.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_Lat_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix GroundTheory.Automorphic
namespace PositivityTheory.RgUd.T.Desc.SLT
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT.Bi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private theorem smulA_injective' (m : ℕ) :
    Function.Injective (smulA (k := k) (n := n) (pi k ^ m)) := by
  have hp : pi k ^ m ≠ 0 :=
    pow_ne_zero _ ((Valuation.ne_zero_iff _).1 (GLnLocal.valuation_uniformizer_ne_zero k))
  intro x y hxy
  exact smul_right_injective (Matrix (Fin n) (Fin n) k) hp hxy
end PositivityTheory.RgUd.T.Desc.SLT
end
end

set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT.Bi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.T.Desc.SLT
namespace Bi
theorem _root_.solution (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (m r : ℕ) :
    (Lat Z (m + r)).relIndex (Lat Z m) = (Lat Z r).relIndex (Lat Z 0) := by
  rw [Lat_add Z m r, Lat_eq_map Z m,
    AddSubgroup.relIndex_map_map_of_injective _ _ (smulA_injective' m)]
end Bi
end PositivityTheory.RgUd.T.Desc.SLT
