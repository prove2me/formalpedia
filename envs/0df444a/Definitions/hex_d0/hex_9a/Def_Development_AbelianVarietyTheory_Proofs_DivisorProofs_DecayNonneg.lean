-- Prove2me | Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T20:57:19.407746+00:00
-- url     : https://prove2.me/theorems/d09a02b5-5374-5e28-bb2b-52397521e70b
-- title:
--   Decay Nonneg
-- statement:
--   Definitions and structural lemmas for Decay Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DecayNonneg.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IdeleDecay
open scoped Classical
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def coord (x : AE F E) : Fin (Module.finrank F E) → AF F :=
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  (Algebra.TensorProduct.basis (AF F) (Module.finBasis F E)).equivFun x
def size (x : AE F E) : ℝ := ∑ i, ‖evI F (coord F E x i)‖
def decay (N m : ℕ) (l : (AE F E)ˣ) : ℝ :=
  if ∀ i v, evFin F v ((m : AF F) * coord F E l.1 i) ∈ v.adicCompletionIntegers F then
    ((1 + size F E l.1) ^ N)⁻¹ else 0
variable {F E}
end GlobalTheory.IdeleDecay


