-- Prove2me | Definitions.hex_98.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_BandOps
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_BandOps
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:56:57.397331+00:00
-- url     : https://prove2.me/theorems/98f26ce5-0da4-5bdd-ba07-d2a3d574db5b
-- title:
--   Band Ops
-- statement:
--   Definitions and structural lemmas for Band Ops, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/BandOps.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GroundTheory.Automorphic UpperTheory.V.Cm
namespace UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
def itw (g : GA E n) : Subalgebra ℂ (UC E n) where
  carrier := {u | ∃ u', uC E n u * rt E n g = rt E n g * uC E n u'}
  mul_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' * b', by rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, map_mul, mul_assoc]⟩
  add_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' + b', by rw [map_add, add_mul, ha, hb, map_add, mul_add]⟩
  algebraMap_mem' r := ⟨algebraMap _ _ r, by rw [AlgHom.commutes]; exact Algebra.commutes _ _⟩
end UpperTheory.ConvolutionTheory.BW


