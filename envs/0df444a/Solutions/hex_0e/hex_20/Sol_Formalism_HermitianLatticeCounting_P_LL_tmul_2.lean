-- Prove2me | solution 2 for Formalism.HermitianLatticeCounting.P.LL_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:49:16.5479+00:00
-- url     : https://prove2.me/submissions/5bd32a21-863b-4982-a3b7-96c65ad7abeb

import Definitions.hex_06.hex_1a.Def_Formalism_FlagUnipotentLattices_InterlaceBlocksW
import Definitions.hex_c9.hex_b5.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_InterlacingOfBlocksSecondCase
import Definitions.hex_d6.hex_a1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LanglandsParameterEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HermitianLatticeCounting.S8 TensorProduct Finset
set_option linter.all false
noncomputable section
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
theorem solution {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] {n : ℕ}
    (ℓ : V →ₗ[ℂ] U) (a : Fin n) (v : V) (y : Fin n → ℂ) : LLmap ℓ a (v ⊗ₜ[ℂ] y) = y a • ℓ v := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
