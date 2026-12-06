-- Prove2me | Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAutomorphismMeasureScaling
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAutomorphismMeasureScaling
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:10:46.593837+00:00
-- url     : https://prove2.me/theorems/330bb15c-e7ef-5d6b-b40e-ffa4d29d6b5a
-- title:
--   Adelic Automorphism Measure Scaling
-- statement:
--   Definitions and structural lemmas for Adelic Automorphism Measure Scaling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAutomorphismMeasureScaling.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.LeviModulus
def colCE (R : Type) [TopologicalSpace R] [AddCommGroup R] (b : ℕ) : Matrix (Fin b) (Fin 1) R ≃ₜ+ (Fin b → R) where
  toFun u i := u i 0
  invFun x := Matrix.of fun i _ => x i
  left_inv u := by
    ext i j
    rw [Subsingleton.elim j 0]
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_pi fun i => continuous_id.matrix_elem i 0
  continuous_invFun := continuous_pi fun i => continuous_pi fun _ => continuous_apply i
end GlobalTheory.LeviModulus


