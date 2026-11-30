-- Prove2me | solution 1 for GlobalTheory.PBFc.crossT_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T23:15:35.126037+00:00
-- url     : https://prove2.me/submissions/24d7c7c9-e70a-4c49-9016-f16bc2049302

import Mathlib
import Definitions.hex_49.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossTZeroRight
import Definitions.hex_76.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullAwChainsBijective
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Definitions.hex_a7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossProductTwistedLeibnizRule
import Theorems.hex_1a.hex_ce.Thm_P2M_GlobalTheory_PBFc_evT___bab6b3cf1949
import Theorems.hex_ae.hex_2c.Thm_GlobalTheory_PBFc_d_xv
import Theorems.hex_34.hex_4d.Thm_GlobalTheory_PBFc_evT_usmul
import Theorems.hex_7f.hex_dd.Thm_GlobalTheory_PBFc_evT_crossT_xv
import Theorems.hex_8c.hex_b5.Thm_GlobalTheory_PBFc_hB_crossT
import Theorems.hex_13.hex_07.Thm_GlobalTheory_PBFc_vB_crossT
import Theorems.hex_06.hex_17.Thm_GlobalTheory_EtC_CupSpec_sg_add
import Theorems.hex_ca.hex_6b.Thm_GlobalTheory_EtC_CupSpec_sg_neg
import Theorems.hex_6b.hex_4d.Thm_GlobalTheory_EtC_CupSpec_sg_one
import Theorems.hex_57.hex_d9.Thm_GlobalTheory_EtC_CupSpec_sg_smul
import Theorems.hex_c5.hex_b1.Thm_GlobalTheory_EtC_CupSpec_sg_sq
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec GlobalTheory.EZ GlobalTheory.PBFc
noncomputable section
open GlobalTheory GlobalTheory.PBFc
variable {R : Type} [CommRing R]
namespace GlobalTheory.PBFc
theorem _root_.solution {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) {B : Spc}
    (ℓ : twX E V ⟶ (Functor.const SimplexCategoryᵒᵖ).obj B) {I J K : Cx R} (μ : Pair I J K) {n m k n' m' k' : ℤ}
    (hk : n + m = k) (hn : n + 1 = n') (hm : m + 1 = m') (hk' : k + 1 = k') (hk₁ : n' + m = k') (hk₂ : n + m' = k')
    (α : Cochain ((chains R).obj E) I n) (z : Cochain ((chains R).obj B) J m) :
    δ k k' (crossT V ℓ μ hk α z) = crossT V ℓ μ hk₁ (δ n n' α) z + n.negOnePow • crossT V ℓ μ hk₂ α (δ m m' z) := by
  refine evT_ext _ _ fun a b t ht U y => ?_
  rw [evT_add, evT_usmul, evT_δ hk' _ a b (-((a + b : ℕ) : ℤ) + k) t rfl ht U y, evT_crossT_xv, evT_crossT_xv,
    evT_crossT_xv, hB_crossT, vB_crossT]
  have hd := d_xv μ hn hm α z (-((a + b : ℕ) : ℤ) + k) t (by omega) a b (baseS V y) (vertS V ℓ y) (by push_cast; omega)
  rw [Sec.map] at hd
  rw [Sec.map, map_zsmul, hd]
  clear hd
  subst hn hm hk hk'
  have e1 : sg ((m + 1) * (a : ℤ)) = sg (m * a) * sg a := by rw [add_mul, one_mul, sg_add]
  rw [e1]
  simp only [sg_smul, sg_add, sg_neg, sg_one]
  have q1 := sg_sq m
  have q2 := sg_sq n
  have q3 := sg_sq (a : ℤ)
  have q4 := sg_sq (m * (a : ℤ))
  generalize sg m = σm at *
  generalize sg n = σn at *
  generalize sg (a : ℤ) = σa at *
  generalize sg (m * (a : ℤ)) = σ at *
  match_scalars <;> first | ring1 | linear_combination (-(σ * σn)) * q1 | linear_combination (σ * σn) * q1
end GlobalTheory.PBFc
