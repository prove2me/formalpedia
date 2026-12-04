-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.KInv.part_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:10:26.051754+00:00
-- url     : https://prove2.me/submissions/fce160b2-3057-46ac-b01a-1811f20e0b1c

import Definitions.hex_de.hex_0a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_Lint
import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_0e.hex_4b.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_KAtCompact
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_f2.Thm_PositivityTheory_ThKCT_Fr_mat_inj
import Theorems.hex_64.hex_5f.Thm_PositivityTheory_ThKG_Loc_Cone_mat_inj
import Theorems.hex_3a.hex_c2.Thm_PositivityTheory_ThKG_Loc_Cone_partU_sub_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.KInv
open scoped TensorProduct NNReal ENNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf PositivityTheory.ThKG.Loc.Cone
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
namespace PositivityTheory.ThKG.Loc.KInv
theorem _root_.solution {v : Pl F} {g : UA σ Y.J} (hg : g ∈ UAt σ Y (evFin F v)) : partU (idem_mul_self v) g = g := by
  have h := hg (1 - idem F v) (by rw [map_sub, map_one, Cone.evFin_idem_self, sub_self])
  refine Cone.mat_inj (sub_left_inj (a := 1) |>.1 ?_)
  rw [partU_sub_one]
  rw [sub_smul, one_smul, sub_eq_zero] at h
  exact h.symm
end PositivityTheory.ThKG.Loc.KInv
