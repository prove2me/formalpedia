-- Prove2me | solution 1 for GlobalTheory.Mem.Isom.IsoMat.derEnd_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:18:38.040006+00:00
-- url     : https://prove2.me/submissions/4ae539c6-40f3-4fe3-b49b-8faf49816333

import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEq
import Definitions.hex_82.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorCommutesIsometry
import Theorems.hex_0e.hex_b5.Thm_GlobalTheory_Mem_Isom_IsoMat_conjSm_apply
import Theorems.hex_bf.hex_c2.Thm_GlobalTheory_Mem_Isom_IsoMat_RderC_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open GlobalTheory.Mem.Isom.IsoMat
variable {D : D7} {V V' : HSp D} (I : IsoMat V V') {θ : InfF D}
namespace GlobalTheory.Mem.Isom.IsoMat
theorem _root_.solution (hθ : IsInfFam θ) (τ : D.what₂.Tau) (Z : Matrix (Fin V'.rank) (Fin V'.rank) ℂ) :
    GlobalTheory.Mem.RealTranslate.derEnd hθ τ Z = I.conjSm hθ (GlobalTheory.Mem.RealTranslate.derEnd hθ τ (I.symm.adP τ Z)) := by
  refine LinearMap.ext fun ψ => ?_
  obtain ⟨φ, rfl⟩ := (I.trSm hθ).surjective ψ
  rw [conjSm_apply]
  exact Subtype.ext (I.RderC_tr hθ τ Z φ.1)
end GlobalTheory.Mem.Isom.IsoMat
