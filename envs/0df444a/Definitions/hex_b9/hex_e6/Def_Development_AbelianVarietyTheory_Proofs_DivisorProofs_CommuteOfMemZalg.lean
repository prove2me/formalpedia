-- Prove2me | Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T18:49:46.126316+00:00
-- url     : https://prove2.me/theorems/b9e62283-bd3a-5337-8283-f6cad63bc726
-- title:
--   Commute Of Mem Zalg
-- statement:
--   Definitions and structural lemmas for Commute Of Mem Zalg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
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
namespace GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
section Capelli
variable {A : Type} [Ring A]
variable [Algebra ℂ A] {n : ℕ}
def GlRel (e : Fin n → Fin n → A) : Prop :=
  ∀ i j k l, e i j * e k l - e k l * e i j = (if j = k then e i l else 0) - (if l = i then e k j else 0)
end Capelli
section Lie
open GlobalTheory.CuspRep NumberField
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def mulL (x y : Lie E a) : Lie E a := Matrix.of.symm (Matrix.of x * Matrix.of y)
def lmul (x : Lie E a) : Lie E a →L[ℝ] Lie E a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => mulL x y
      map_add' := fun y z => Matrix.mul_add (Matrix.of x) (Matrix.of y) (Matrix.of z)
      map_smul' := fun c y => Matrix.mul_smul (Matrix.of x) c (Matrix.of y) }
def rmul (y : Lie E a) : Lie E a →L[ℝ] Lie E a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => mulL x y
      map_add' := fun x z => Matrix.add_mul (Matrix.of x) (Matrix.of z) (Matrix.of y)
      map_smul' := fun c x => Matrix.smul_mul c (Matrix.of x) (Matrix.of y) }
end Lie
end GlobalTheory.QuantumMinorCharts
end


