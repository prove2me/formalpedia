-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.exists_compact_nhds_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:23:37.059557+00:00
-- url     : https://prove2.me/submissions/1727f43f-77bd-4a78-80a1-8a095208e424

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_e3.hex_3f.Thm_Formalism_L2_SG_PoincareInHH_Cut_level_subgroup_isClopen
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hKL : X.LevelSubgroupNormalized) (hR : FoldReadyX X) :
    ∃ C : Set X.B.I.Gf, IsCompact C ∧ C ∈ nhds (1 : X.B.I.Gf) ∧ C ⊆ X.K2 ∧ MeasurableSet C ∧
      0 < X.B.μf C ∧ X.B.μf C < ⊤ := by
  have := hR.1
  have := hR.2.2.1
  haveI : T2Space X.B.I.Gf :=
    T2Space.of_injective_continuous (f := fun x : X.B.I.Gf => ((1 : X.B.I.Ginf), x))
      (fun a b h => (Prod.mk.inj h).2) (continuous_const.prodMk continuous_id)
  have := X.B.haar
  obtain ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds (1 : X.B.I.GA)
  have hK1 : K ∈ nhds ((1 : X.B.I.Ginf), (1 : X.B.I.Gf)) := hKn
  rw [mem_nhds_prod_iff] at hK1
  obtain ⟨U, hU, V, hV, hUV⟩ := hK1
  have hC'n : Prod.snd '' K ∈ nhds (1 : X.B.I.Gf) := by
    refine Filter.mem_of_superset hV fun v hv => ⟨((1 : X.B.I.Ginf), v), hUV ⟨mem_of_mem_nhds hU, hv⟩, rfl⟩
  have hC'c : IsCompact (Prod.snd '' K) := hKc.image continuous_snd
  have hKo := (level_subgroup_isClopen X hK hKL)
  refine ⟨Prod.snd '' K ∩ X.K2, hC'c.inter_right hKo.isClosed,
    Filter.inter_mem hC'n (hKo.isOpen.mem_nhds hK.1), Set.inter_subset_right,
    (hC'c.inter_right hKo.isClosed).isClosed.measurableSet, ?_, (hC'c.inter_right hKo.isClosed).measure_lt_top⟩
  exact X.B.μf.measure_pos_of_mem_nhds (Filter.inter_mem hC'n (hKo.isOpen.mem_nhds hK.1))
end Formalism.L2.SG.PoincareInHH.Cut
