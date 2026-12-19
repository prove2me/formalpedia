-- Prove2me | Definitions.hex_f4.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmoothAlt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmoothAlt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:43:59.852685+00:00
-- url     : https://prove2.me/theorems/f43586f3-9674-50d8-ba01-77832ac99b3b
-- title:
--   Tens Smooth Alt
-- statement:
--   Definitions and structural lemmas for Tens Smooth Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TensSmoothAlt.lean

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
import Definitions.hex_8f.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_PositionOf
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory
open scoped ContDiff
namespace UpperTheory.ConvolutionTheory.L1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E ≃ₐ[F] E} {m : ℕ}
def cR (D : InfD σ m) (i : Fin (m + 1)) : InfiniteAdeleRing E →+* InfiniteAdeleRing F :=
  (Pi.evalRingHom (fun _ : Fin (m + 1) => InfiniteAdeleRing F) i).comp D.e.toRingHom
theorem continuous_cR (D : InfD σ m) (i : Fin (m + 1)) : Continuous (cR D i) :=
  (continuous_apply i).comp D.cont
def thetaR (D : InfD σ m) (n : ℕ) (i : Fin (m + 1)) : ArchMatrix E n →+* ArchMatrix F n :=
  (archMatrixEquiv F n).toRingHom.comp ((RingHom.mapMatrix (cR D i)).comp (archMatrixEquiv E n).symm.toRingHom)
theorem continuous_thetaR (D : InfD σ m) (n : ℕ) (i : Fin (m + 1)) : Continuous (thetaR D n i) := by
  have h1 : Continuous fun M : Matrix (Fin n) (Fin n) (InfiniteAdeleRing E) => M.map (cR D i) :=
    continuous_id.matrix_map (continuous_cR D i)
  exact (continuous_archMatrixEquiv F n).comp (h1.comp (continuous_archMatrixEquiv_symm E n))
def thetaL (D : InfD σ m) (n : ℕ) (i : Fin (m + 1)) : archLie E n →L[ℝ] archLie F n where
  toFun Y := ⟨thetaR D n i (Y : ArchMatrix E n), Submodule.mem_top⟩
  map_add' X Y := Subtype.ext (map_add (thetaR D n i) _ _)
  map_smul' c X := Subtype.ext (map_real_smul (thetaR D n i) (continuous_thetaR D n i) c _)
  cont := ((continuous_thetaR D n i).comp continuous_subtype_val).subtype_mk _
end UpperTheory.ConvolutionTheory.L1


