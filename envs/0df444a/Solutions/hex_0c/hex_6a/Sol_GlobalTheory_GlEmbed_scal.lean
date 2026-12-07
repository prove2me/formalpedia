-- Prove2me | solution 1 for GlobalTheory.GlEmbed.scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:59:09.26949+00:00
-- url     : https://prove2.me/submissions/4143e995-e3b3-4b1f-89e4-697b34a060fd

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlEmbed
variable {A k : Type} [CommRing A] [Field k] {m : Type} [Fintype m] [DecidableEq m]
variable (c : A →+* A) (e : A) (pr : A →+* k) (sec : k →+ A) (J Ji : Matrix m m A)
variable (he : e * e = e) (hef : e * c e = 0) (pr_sec : ∀ a, pr (sec a) = a) (sec_pr : ∀ x, sec (pr x) = e * x)
include he hef pr_sec sec_pr
namespace GlobalTheory.GlEmbed
theorem _root_.solution : c e * c e = c e ∧ (1 - e - c e) * e = 0 ∧ (1 - e - c e) * c e = 0 ∧
    (1 - e - c e) * (1 - e - c e) = 1 - e - c e := by
  have hff : c e * c e = c e := by rw [← map_mul, he]
  have hue : (1 - e - c e) * e = 0 := by rw [sub_mul, sub_mul, one_mul, he, mul_comm (c e) e, hef]; ring
  have huf : (1 - e - c e) * c e = 0 := by rw [sub_mul, sub_mul, one_mul, hef, hff]; ring
  refine ⟨hff, hue, huf, ?_⟩
  calc (1 - e - c e) * (1 - e - c e) = (1 - e - c e) - (1 - e - c e) * e - (1 - e - c e) * c e := by ring
    _ = 1 - e - c e := by rw [hue, huf]; ring
end GlobalTheory.GlEmbed
