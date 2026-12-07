-- Prove2me | solution 1 for GlobalTheory.GlEmbed.hQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:47:17.479062+00:00
-- url     : https://prove2.me/submissions/1e7ff9cb-9914-400c-88c6-8095f945b75c

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis
import Theorems.hex_13.hex_e0.Thm_GlobalTheory_GlEmbed_secM_supp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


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
theorem _root_.solution (G : Matrix m m k) : e • (J * G.map sec * Ji) = J * G.map sec * Ji := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, secM_supp e pr sec pr_sec sec_pr]
end GlobalTheory.GlEmbed
