-- Prove2me | solution 2 for GlobalTheory.UnitaryPolar.polar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:19:44.598059+00:00
-- url     : https://prove2.me/submissions/5b78f230-8697-48e1-9d52-5bd80e1310a0

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_5d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarDecompositionIndefiniteUnitary
import Theorems.hex_75.hex_20.Thm_GlobalTheory_UnitaryPolar_polar_inv
import Theorems.hex_f8.hex_be.Thm_GlobalTheory_UnitaryPolar_jm_mul_self
import Theorems.hex_38.hex_19.Thm_GlobalTheory_UnitaryPolar_jm_conjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.UnitaryPolar
open Matrix
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.UnitaryPolar
theorem _root_.solution (R S : ℕ) (u : Mat R S) (hu : uᴴ * Jm R S * u = Jm R S) :
    ∃ k q : Mat R S, kᴴ * Jm R S * k = Jm R S ∧
      Jm R S * k = k * Jm R S ∧ qᴴ * Jm R S * q = Jm R S ∧ Jm R S * q * Jm R S * q = 1 ∧ u = k * q * q :=
  polar_inv (jm_mul_self R S) (jm_conjTranspose R S) hu
end GlobalTheory.UnitaryPolar
