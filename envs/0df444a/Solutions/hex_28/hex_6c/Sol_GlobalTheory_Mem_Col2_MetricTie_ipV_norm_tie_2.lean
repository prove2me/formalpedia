-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.MetricTie.ipV_norm_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:13:31.54238+00:00
-- url     : https://prove2.me/submissions/e1f95f3a-042b-4d9e-8972-dc59b5dc6a4d

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
import Definitions.hex_39.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Theorems.hex_58.hex_31.Thm_GlobalTheory_Mem_Col2_MetricTie_norm_step
import Theorems.hex_e6.hex_3e.Thm_GlobalTheory_Mem_Col2_MetricTie_ipVal_step
import Theorems.hex_b1.hex_f7.Thm_GlobalTheory_Mem_Col2_MetricTie_shiftOf_lamT
import Theorems.hex_17.hex_45.Thm_GlobalTheory_Mem_Col2_MetricTie_nfAll_lamT
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_88.hex_98.Thm_Formalism_L2_Col_gramC_one
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_spaces_in_coordinates
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Col2.MetricTie
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m) (eY : (I.chain l u a).Y i ≃ Formalism.L2.Forms.Fr (I.rec7 l Z) i hi), I.IdY l Z u a i hi eY → IpVTieG (D := (I.rec7 l Z)) (I.fm l u a) eY ∧ NormTieG (D := (I.rec7 l Z)) (I.fm l u a) eY := by
  intro B X I hI hp l Z u a i hi eY hY
  have hg : gramN (I.rec7 l Z) i hi = 1 := ((GlobalTheory.Mem.Col2.TC.spaces_in_coordinates I hI hp l Z).2.2.2 i hi).1
  have hG : ∀ (e : (I.rec7 l Z).what₂.Tau → (I.rec7 l Z).host.E →+* ℂ) τ, gramC (gramN (I.rec7 l Z) i hi) e τ = 1 := fun e τ => by
    rw [hg, gramC_one]
  refine ⟨fun c o ho P _ Q _ => ?_, fun s x Pc hP o ho => ?_⟩
  · exact MetricTie.ipVal_step B.fields.emb B.embLL (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) (MetricTie.nfAll_lamT _ _)
      (MetricTie.shiftOf_lamT (B.hcW u) i) (hG _) eY hY o ho P Q
  · exact @MetricTie.norm_step _ _ _ _ _ _ _ _ _ _ _ B.fields.emb B.embLL (GlobalTheory.Mem.Col2.lamT (B.hcW u) i) (I.stp u a i) (base_fOk B)
      ((l.ch u a).step i) ((l.fmL u a).fam i) ((I.chIn u a).clFin (l.ch u a) i) _ (MetricTie.nfAll_lamT _ _) _
      (MetricTie.shiftOf_lamT (B.hcW u) i) _ _ (hG _) eY hY s x Pc hP o ho
end GlobalTheory.Mem.Col2.MetricTie
