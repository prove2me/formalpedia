-- Prove2me | Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
-- name    : Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:19:38.260257+00:00
-- url     : https://prove2.me/theorems/6b6b78f5-0fd2-5d2b-8473-e209b6bb0e05
-- title:
--   Act All Mem Int Span At G
-- statement:
--   Definitions and structural lemmas for Act All Mem Int Span At G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ActAllMemIntSpanAtG.lean

import Definitions.hex_d0.hex_ad.Def_Formalism_LocalToGlobal_GlobalTheory_ElemZeroZeroMulApply
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_c9.hex_1a.Thm_Formalism_GradedWeylDivisibility_rowActMul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_bf.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_bord_succ_succ
import Theorems.hex_61.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_bord_succ_zero
import Theorems.hex_f2.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_bord_zero_succ
import Theorems.hex_82.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_bord_zero_zero
import Theorems.hex_4b.hex_e2.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_colS_apply
import Theorems.hex_eb.hex_07.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_rowS_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_zero_eq_succ_iff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.bord_succ_succ
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.bord_succ_zero
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.bord_zero_succ
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.bord_zero_zero
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.colS_apply
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.rowS_apply
attribute [local simp] Formalism.L2.GlobalTheoryTheory.ColValS.zero_eq_succ_iff
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.GradedWeylDivisibility
section IntW
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) (w : Pl.Pl)
theorem intW_isUnit_iff (x : intW Pl w) : IsUnit x ↔ Pl.val w (x : LL) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have e : ((u : intW Pl w) : LL) * (((u⁻¹ : (intW Pl w)ˣ) : intW Pl w) : LL) = 1 := congrArg Subtype.val u.mul_inv
    have h1 : Pl.val w ((u : intW Pl w) : LL) + Pl.val w (((u⁻¹ : (intW Pl w)ˣ) : intW Pl w) : LL) = 0 := by
      rw [← AddValuation.map_mul, e, AddValuation.map_one]
    have ha : (0 : WithTop ℤ) ≤ Pl.val w ((u : intW Pl w) : LL) := (u : intW Pl w).2
    have hb : (0 : WithTop ℤ) ≤ Pl.val w (((u⁻¹ : (intW Pl w)ˣ) : intW Pl w) : LL) := (u⁻¹ : (intW Pl w)ˣ).1.2
    exact ((add_eq_zero_iff_of_nonneg ha hb).1 h1).1
  · intro h
    have hx0 : (x : LL) ≠ 0 := by
      intro h0
      rw [h0, AddValuation.map_zero] at h
      exact WithTop.top_ne_zero h
    have hinv : (x : LL)⁻¹ ∈ intW Pl w := by
      show (0 : WithTop ℤ) ≤ Pl.val w (x : LL)⁻¹
      rw [AddValuation.map_inv, h, neg_zero]
    have hxy : x * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
    exact ⟨⟨x, ⟨_, hinv⟩, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩
instance intW_isLocalRing : IsLocalRing (intW Pl w) := by
  have : Nontrivial (intW Pl w) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_nonunits_add (fun a b ha hb => ?_)
  rw [mem_nonunits_iff, intW_isUnit_iff] at ha hb ⊢
  have ha0 : (0 : WithTop ℤ) ≤ Pl.val w (a : LL) := a.2
  have hb0 : (0 : WithTop ℤ) ≤ Pl.val w (b : LL) := b.2
  have ha' : 0 < Pl.val w (a : LL) := lt_of_le_of_ne ha0 (Ne.symm ha)
  have hb' : 0 < Pl.val w (b : LL) := lt_of_le_of_ne hb0 (Ne.symm hb)
  have hle : min (Pl.val w (a : LL)) (Pl.val w (b : LL)) ≤ Pl.val w ((a : LL) + (b : LL)) :=
    AddValuation.map_add _ _ _
  exact ne_of_gt (lt_of_lt_of_le (lt_min ha' hb') hle)
end IntW
section Row
variable {K : Type} [CommRing K]
theorem rowAct_one {r n : ℕ} (f : MvPolynomial (Fin r × Fin n) K) :
    rowAct K (1 : Matrix (Fin r) (Fin r) K) f = f := by
  have h : rowAct K (n := n) (1 : Matrix (Fin r) (Fin r) K) = AlgHom.id K (MvPolynomial (Fin r × Fin n) K) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [rowAct, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1]
    · simp
    · intro c _ hc
      simp [Matrix.one_apply_ne' hc]
    · simp
  rw [h, AlgHom.id_apply]
end Row
section WO
variable {K : Type} [Field K] (O : Subring K)
def wO (n : ℕ) (ν : Fin n → ℕ) : Submodule O (MvPolynomial (Fin n × Fin n) K) :=
  Submodule.span O (MvPolynomial.map (Int.castRingHom K) '' (weyl ℤ n n le_rfl ν : Set (MvPolynomial (Fin n × Fin n) ℤ)))
def stabM (n : ℕ) (ν : Fin n → ℕ) : Submonoid (Matrix (Fin n) (Fin n) O) where
  carrier := {g | ∀ f ∈ wO O n ν, rowAct K (g.map O.subtype) f ∈ wO O n ν}
  one_mem' := by
    intro f hf
    rw [Matrix.map_one _ (map_zero _) (map_one _), rowAct_one]
    exact hf
  mul_mem' := by
    intro g h hg hh f hf
    rw [Matrix.map_mul]
    have := congrArg (fun φ => φ f) (rowActMul K n n (h.map O.subtype) (g.map O.subtype))
    simp only [AlgHom.coe_comp, Function.comp_apply] at this
    rw [← this]
    exact hh _ (hg f hf)
end WO
def subAll {K : Type} [Field K] {ι : Type} {n : ℕ} (g : ι → Matrix (Fin n) (Fin n) K) :
    MvPolynomial (ι × Fin n × Fin n) K →ₐ[K] MvPolynomial (ι × Fin n × Fin n) K :=
  MvPolynomial.aeval (fun v : ι × Fin n × Fin n => ∑ b, MvPolynomial.C (g v.1 b v.2.1) * MvPolynomial.X (v.1, b, v.2.2))
section Span
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) {Tau : Type} [Fintype Tau] (w : Pl.Pl) {n : ℕ}
  (lam : Tau → DomWeight n)
def isO : Submodule (intW Pl w) (MvPolynomial (Tau × Fin n × Fin n) LL) where
  carrier := (Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam : Set (MvPolynomial (Tau × Fin n × Fin n) LL))
  add_mem' ha hb := (Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam).add_mem ha hb
  zero_mem' := (Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam).zero_mem
  smul_mem' := by
    intro c p hp
    induction hp using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨r, f, hr, hf, rfl⟩ := hx
      refine AddSubgroup.subset_closure ⟨(c : LL) * r, f, (intW Pl w).mul_mem c.2 hr, hf, ?_⟩
      rw [Subring.smul_def, smul_smul]
    | zero => rw [smul_zero]; exact (Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam).zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact (Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam).add_mem hx hy
    | neg x _ hx => rw [smul_neg]; exact (Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam).neg_mem hx
end Span
end Formalism.L2.GlobalTheoryTheory.ColValS


