-- Prove2me | solution 1 for GlobalTheory.DepthRowLem.mulVec_mem_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T21:00:55.783737+00:00
-- url     : https://prove2.me/submissions/aaad19f1-425c-41b5-ab98-3a5443a4b8c2

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_89.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeRowMulVecMemModulusScaledCompletion
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.DepthRowLem
variable {D : D7}
namespace GlobalTheory.DepthRowLem
theorem _root_.solution {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)}
    {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)} (𝔪 : Ideal (𝓞 D.host.E)) {x : Matrix (Fin m) (Fin n) D.host.E}
    (hx : x ∈ 𝔪 • homLat Λ Λ') {y : Fin n → D.host.E} (hy : y ∈ Λ) : x *ᵥ y ∈ 𝔪 • Λ' := by
  refine Submodule.smul_induction_on hx (fun a ha h hh => ?_) (fun x x' hx hx' => ?_)
  · rw [smul_mulVec]; exact Submodule.smul_mem_smul ha (hh y hy)
  · rw [add_mulVec]; exact add_mem hx hx'
end GlobalTheory.DepthRowLem
