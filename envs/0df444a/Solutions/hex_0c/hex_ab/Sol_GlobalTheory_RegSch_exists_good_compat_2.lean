-- Prove2me | solution 2 for GlobalTheory.RegSch.exists_good_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:41.039224+00:00
-- url     : https://prove2.me/submissions/f6f681c1-dbfa-48eb-bb14-966c94f2e704

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_b9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGoodCompatThree
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_RegSch_StdPos_exists_lattice_std
import Theorems.hex_9b.hex_f7.Thm_GlobalTheory_RegSch_StdPos_exists_adelic_frame_std
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_89.hex_b2.Thm_GlobalTheory_MixModel_HypDec_sum_eq_one_rat
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_MixModel_gram_conjTranspose
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix StdPos
namespace GlobalTheory.RegSch
theorem _root_.solution : ∀ (D : D7) (T T' : HSp D) (t : ℕ) (d : HypDec T T' t) (l' : GlobalTheory.RegSch.Lvl T'), l'.Good →
    ∃ l : GlobalTheory.RegSch.Lvl T, l.Good ∧ GlobalTheory.RegSch.Compat d l l' := by
  intro D T T' t d l' hl'
  have sw : ∀ {k l : ℕ} {A : Matrix (Fin T.rank) (Fin k) D.host.E} {B : Matrix (Fin T.rank) (Fin l) D.host.E}
      {C : Matrix (Fin k) (Fin l) D.host.E}, Aᴴ * T.gram * B = C → Bᴴ * T.gram * A = Cᴴ := fun h => by
    rw [← h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, gram_conjTranspose, Matrix.mul_assoc]
  have XY := (sw d.e'e).trans conjTranspose_one
  have XI := (sw d.i₀e).trans conjTranspose_zero
  have YI := (sw d.i₀e').trans conjTranspose_zero
  have h0 := isHermND_gram T'
  have hu : IsUnit T'.gram.det := h0.2.isUnit
  have QX : d.q0 * d.e = 0 := by rw [HypDec.q0, Matrix.mul_assoc, d.i₀e, Matrix.mul_zero]
  have QY : d.q0 * d.e' = 0 := by rw [HypDec.q0, Matrix.mul_assoc, d.i₀e', Matrix.mul_zero]
  have QI : d.q0 * d.i₀ = 1 := by rw [HypDec.q0, Matrix.mul_assoc, d.iso, nonsing_inv_mul _ hu]
  obtain ⟨L, hL, hd, hs⟩ := exists_lattice_std D.sp.cm.sig T.gram (isHermND_gram T).2 h0.2 hl'.1 hl'.2.1
    (X := d.e) (Y := d.e') (I := d.i₀) (Q := d.q0) d.ee d.e'e' d.e'e XY XI YI QX QY QI
    (mul_nonsing_inv_cancel_left _ _ hu) d.sum_eq_one_rat
  have := (isCMExt_host D).1
  obtain ⟨a, ha, hf⟩ := exists_adelic_frame_std D.sp.cm.sig T.gram d.rank_add (X := d.e) (Y := d.e') (I := d.i₀)
    (Q := d.q0) d.ee d.e'e' d.e'e XY d.i₀e d.i₀e' XI YI d.iso QX QY QI l'.c hl'.2.2 (P := d.pX) (P' := d.pY) (Q' := d.p0)
    rfl rfl rfl
  exact ⟨⟨L, a⟩, ⟨hL, hd, ha⟩, hs, hf⟩
end GlobalTheory.RegSch
