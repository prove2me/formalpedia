-- Prove2me | Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:22:38.468964+00:00
-- url     : https://prove2.me/theorems/b7ecb79d-e7bc-5ab0-9c0f-feab85d8c5de
-- title:
--   Mem Supp On Iff Idem Mul Of Natural
-- statement:
--   Definitions and structural lemmas for Mem Supp On Iff Idem Mul Of Natural, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemSuppOnIffIdemMulOfNatural.lean

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameLawsOfModuli
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Theorems.hex_f6.hex_ee.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_map
import Theorems.hex_b0.hex_31.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_spec
import Theorems.hex_8f.hex_64.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_isClopen
import Theorems.hex_af.hex_4a.Thm_Formalism_L2_Pj_CompSplitPfD_cspD_comp_disj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_11.hex_78.Thm_GlobalTheory_AllWt_mul_mem_secZ
import Theorems.hex_02.hex_bd.Thm_GlobalTheory_AllWt_mul_mem_suppOn
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_13.hex_4a.Thm_GlobalTheory_FlatLine_ConstSec_inv_mem_suppOn
import Theorems.hex_b1.hex_97.Thm_GlobalTheory_FlatLine_ConstSec_sig_mem_suppOn
import Theorems.hex_82.hex_39.Thm_GlobalTheory_FlatLine_idem_mem_suppOn
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_1b.hex_d6.Thm_GlobalTheory_SqZero_IsLiftAlong_mul_inv_mem
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_73.hex_80.Thm_GlobalTheory_TransferCompare_evalWD_framed
import Theorems.hex_8e.hex_04.Thm_GlobalTheory_TransferCompare_frBC_framed
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlatLine
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.AllWt
  Formalism.L2.Pj.CompSplitPfB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
theorem evR_of_frMap_test {f : Rul Xo c}
    (hf : IsNatural (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) f) {p : TRing c.F} {S : Type}
    [CommRing S] [Algebra c.F S] {φ : p.R →ₐ[c.F] S} {y : FrPt Xo c p.R} {z : FrPt Xo c S} (h : FrMap φ y z) :
    evR Xo c f z = φ (f p y) := by
  have ht : Tested z := ⟨p, φ, y, h⟩
  unfold evR evalAt
  rw [dif_pos ht]
  exact GlobalTheory.TransferCompare.evalWD_framed Xo c f hf S _ p _ φ _ y z ht.choose_spec.choose_spec.choose_spec h
theorem liesOff_of_map_idem {Z : Comp Xo c} {p : TRing c.F} {S : Type} [CommRing S] [Algebra c.F S]
    {φ : p.R →ₐ[c.F] S} {y : FrPt Xo c p.R} {z : FrPt Xo c S} (h : FrMap φ y z) (h0 : φ (idem Z p y) = 0) :
    LiesOff Z z := fun q hq => by
  have hC := cspB_isClopen (CompSplitPfD.cspD_comp_disj Xo c) Z
  have h1 : cspB_idem _ hC z.x z.x_over = 0 := (cspB_idem_map _ hC φ y.x_over z.x_over h.1).symm.trans h0
  exact (cspB_idem_spec _ hC z.x z.x_over q).2 hq (h1 ▸ q.asIdeal.zero_mem)
theorem mem_suppOn_iff_idem_mul_of_natural {f : Rul Xo c}
    (hf : IsNatural (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) f) (Z : Comp Xo c) :
    f ∈ suppOn Z ↔ idem Z * f = f := by
  refine ⟨fun h => funext fun p => funext fun y => ?_, fun h => ?_⟩
  · obtain ⟨z, hz⟩ := GlobalTheory.TransferCompare.frBC_framed Xo c _ _
      (Ideal.Quotient.mkₐ c.F (Ideal.span {idem Z p y})) y
    have h0 := h _ z (liesOff_of_map_idem hz (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)))
    rw [evR_of_frMap_test hf hz] at h0
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    have h1 : idem Z p y * idem Z p y = idem Z p y := congrFun (congrFun (idem_mul_idem Z) p) y
    show idem Z p y * f p y = f p y
    rw [← ha, mul_left_comm, h1]
  · rw [← h, mul_comm]; exact mul_mem_suppOn _ (idem_mem_suppOn Z)
theorem mem_suppOn_iff_idem_mul {e : Ix Dw → ℤ} {f : Rul Xo c} (hf : f ∈ secZ Xo c e) (Z : Comp Xo c) :
    f ∈ suppOn Z ↔ idem Z * f = f := mem_suppOn_iff_idem_mul_of_natural hf.1 Z
theorem idem_mul_eq {e : Ix Dw → ℤ} {Z : Comp Xo c} {f : Rul Xo c} (hf : f ∈ secZ Xo c e ⊓ suppOn Z) :
    idem Z * f = f := (mem_suppOn_iff_idem_mul hf.1 Z).1 hf.2
namespace ConstSec
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ} {Z : Comp Xo c} {la : Weight Dw}
  {δ : HeightOneSpectrum (𝓞 c.F) → ℝ} (s : ConstSec U x Z la δ)
theorem mul_sig_mul_inv {e : Ix Dw → ℤ} {f : Rul Xo c} (hf : f ∈ secZ Xo c e ⊓ suppOn Z) :
    f * s.sig * s.inv = f := by
  rw [mul_assoc, s.mul_inv, mul_comm, idem_mul_eq hf]
theorem mul_inv_mul_sig {e : Ix Dw → ℤ} {f : Rul Xo c} (hf : f ∈ secZ Xo c e ⊓ suppOn Z) :
    f * s.inv * s.sig = f := by
  rw [mul_right_comm, s.mul_sig_mul_inv hf]
theorem mul_sig_mem {e : Ix Dw → ℤ} {f : Rul Xo c} (hf : f ∈ secZ Xo c e) :
    f * s.sig ∈ secZ Xo c (e + exOf Dw la 0) ⊓ suppOn Z :=
  ⟨mul_mem_secZ hf s.sig_mem, mul_mem_suppOn f s.sig_mem_suppOn⟩
theorem mul_inv_mem {e : Ix Dw → ℤ} {f : Rul Xo c} (hf : f ∈ secZ Xo c (e + exOf Dw la 0)) :
    f * s.inv ∈ secZ Xo c e ⊓ suppOn Z :=
  ⟨add_neg_cancel_right e (exOf Dw la 0) ▸ mul_mem_secZ hf s.inv_mem, mul_mem_suppOn f s.inv_mem_suppOn⟩
def mulEquiv (e : Ix Dw → ℤ) :
    (secZ Xo c e ⊓ suppOn Z : Submodule c.F (Rul Xo c)) ≃ₗ[c.F]
      (secZ Xo c (e + exOf Dw la 0) ⊓ suppOn Z : Submodule c.F (Rul Xo c)) where
  toFun f := ⟨f.1 * s.sig, s.mul_sig_mem f.2.1⟩
  invFun f := ⟨f.1 * s.inv, s.mul_inv_mem f.2.1⟩
  map_add' f g := Subtype.ext (add_mul f.1 g.1 s.sig)
  map_smul' a f := Subtype.ext (smul_mul_assoc a f.1 s.sig)
  left_inv f := Subtype.ext (s.mul_sig_mul_inv f.2)
  right_inv f := Subtype.ext (s.mul_inv_mul_sig f.2)
end ConstSec
end GlobalTheory.FlatLine


