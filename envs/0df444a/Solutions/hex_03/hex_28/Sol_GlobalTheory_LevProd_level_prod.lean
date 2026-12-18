-- Prove2me | solution 1 for GlobalTheory.LevProd.level_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T07:09:17.126533+00:00
-- url     : https://prove2.me/submissions/2457bfab-204f-4a42-9320-5a9c4a7c811b

import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepIndexLeS
import Definitions.hex_d3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryLatticeStepRelationStatement
import Definitions.hex_c4.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryLatticeStepValueStatement
import Definitions.hex_14.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryLatticeLevelStatement
import Definitions.hex_c6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryLatticeTwistStatement
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryLatticeTransportStatement
import Definitions.hex_0c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryStepValue
import Theorems.hex_de.hex_ea.Thm_Formalism_CountingSumsFrames_wt_eq
import Theorems.hex_2a.hex_c4.Thm_Formalism_FourierDecayAlt_P_Fr5_wt_eq
import Theorems.hex_7f.hex_12.Thm_Formalism_FourierDecayAlt_P_Fr8_wt_eq
import Theorems.hex_7c.hex_8b.Thm_Formalism_FourierDecayAlt_P_Herglotz_wt_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_4e.hex_a3.Thm_Formalism_L2_Col_GFam_wt_eq
import Theorems.hex_27.hex_e5.Thm_Formalism_L2_Col_GSD_wt_eq
import Theorems.hex_ee.hex_97.Thm_Formalism_L2_G_Pend_wt_eq
import Theorems.hex_99.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_phi
import Theorems.hex_3a.hex_d5.Thm_GlobalTheory_LevProd_Up_le
import Theorems.hex_58.hex_a1.Thm_GlobalTheory_LevProd_wt_eq
import Theorems.hex_bb.hex_f3.Thm_GlobalTheory_T_true_geometry_lattice_level
import Theorems.hex_5c.hex_40.Thm_GlobalTheory_T_true_geometry_lattice_step_relation
import Theorems.hex_c3.hex_bf.Thm_GlobalTheory_T_true_geometry_lattice_step_value
import Theorems.hex_65.hex_07.Thm_GlobalTheory_T_true_geometry_lattice_transport
import Theorems.hex_98.hex_d7.Thm_GlobalTheory_T_true_geometry_lattice_twist
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepData GlobalTheory.SplitWeil
namespace GlobalTheory.LevProd
theorem _root_.solution : ∀ {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts} {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX} (W : RealPack ex), AllTrue W → ∀ (u : B.Word) (a : GeoAll W u), a.Is → a.True → ∀ j, j + 2 ≤ B.R.m → ∃ Up : Subgroup (GA (I.rec7 l Z) ((I.rec7 l Z).sp.X j)), Up ≤ GfC _ ∧ IsCompact (Up : Set (GA (I.rec7 l Z) ((I.rec7 l Z).sp.X j))) ∧ ∀ t (J : QJ a t), J.Reads → ∀ α : J.Ch j, ∃ (H : ∀ i, Subgroup (GL (XIx (Fin (I.rec7 l Z).R.k) (Fin (I.rec7 l Z).R.t) j) (J.G i).k)) (φ : GA (I.rec7 l Z) ((I.rec7 l Z).sp.X j) →* ((i : Fin J.r) → GL (XIx (Fin (I.rec7 l Z).R.k) (Fin (I.rec7 l Z).R.t) j) (J.G i).k)), (∀ i, H i ≤ KO (J.G i).k _ ∧ MeasurableSet (H i : Set (GL (XIx (Fin (I.rec7 l Z).R.k) (Fin (I.rec7 l Z).R.t) j) (J.G i).k)) ∧ (H i).relIndex (KO (J.G i).k _) ≠ 0 ∧ (J.E i).wt j (α i) = ((((J.E i).m j (H i)).toReal⁻¹ : ℝ) : ℂ)) ∧ (∀ g ∈ Up, ∀ i, φ g i ∈ KO (J.G i).k _) ∧ (∀ x : (i : Fin J.r) → GL (XIx (Fin (I.rec7 l Z).R.k) (Fin (I.rec7 l Z).R.t) j) (J.G i).k, (∀ i, x i ∈ KO (J.G i).k _) → ∃ g ∈ Up, φ g = x) ∧ ∀ g, g ∈ J.A.U j (J.ι j α) ↔ g ∈ Up ∧ ∀ i, φ g i ∈ H i := by
  intro B X I l Z L hT Gi Gl Kc Yd cX ex W hW u a ha hA j hj
  refine ⟨GlobalTheory.LevProd.Up a (j := j) (by omega), GlobalTheory.LevProd.Up_le a j (by omega), GlobalTheory.T.true_geometry_lattice_step_relation W hW u a ha hA j (by omega), fun t J hJ α => ?_⟩
  refine ⟨GlobalTheory.LevProd.H J j (by omega) α, GlobalTheory.LevProd.phi J j (by omega), fun i => ⟨?_, ?_, ?_, GlobalTheory.LevProd.wt_eq J j (by omega) α i⟩,
    GlobalTheory.T.true_geometry_lattice_step_value W hW u a ha hA j (by omega) t J hJ, GlobalTheory.T.true_geometry_lattice_level W hW u a ha hA j (by omega) t J hJ α,
    GlobalTheory.T.true_geometry_lattice_twist W hW u a ha hA j (by omega) t J hJ α⟩
  · exact (GlobalTheory.T.true_geometry_lattice_transport W hW u a ha hA j (by omega) t J hJ α i).1
  · exact (GlobalTheory.T.true_geometry_lattice_transport W hW u a ha hA j (by omega) t J hJ α i).2.1
  · exact (GlobalTheory.T.true_geometry_lattice_transport W hW u a ha hA j (by omega) t J hJ α i).2.2
end GlobalTheory.LevProd
