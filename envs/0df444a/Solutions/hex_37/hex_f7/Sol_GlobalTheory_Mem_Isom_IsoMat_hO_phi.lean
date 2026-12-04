-- Prove2me | solution 1 for GlobalTheory.Mem.Isom.IsoMat.hO_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:41:32.66386+00:00
-- url     : https://prove2.me/submissions/e0736028-0ace-4b16-952c-eea3e71928b9

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Theorems.hex_bb.hex_e6.Thm_GlobalTheory_Mem_Isom_sum_form
import Theorems.hex_f0.hex_39.Thm_GlobalTheory_Mem_Isom_form_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
open GlobalTheory.Mem.Isom.IsoMat
variable {V V' : HSp D} (I : IsoMat V V')
variable {θ : InfF D}
variable (S : HSp D)
namespace GlobalTheory.Mem.Isom.IsoMat
theorem _root_.solution (x y : WO S V) : hO S V' (I.phi S x) (I.phi S y) = hO S V x y := by
  unfold hO
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e := sum_form (cA D) (V'.gram.map (incA D)) (I.phi S x) (I.phi S y) (incA D (S.gram⁻¹ a b)) a b
  have e2 := sum_form (cA D) (V.gram.map (incA D)) x y (incA D (S.gram⁻¹ a b)) a b
  have e3 := form_conj (cA D) (map_gram (incA D) _ (cA D) (fun _ => rfl) I.gram) x y
  exact e.trans ((congrArg (fun M => incA D (S.gram⁻¹ a b) * M b a) e3).trans e2.symm)
end GlobalTheory.Mem.Isom.IsoMat
