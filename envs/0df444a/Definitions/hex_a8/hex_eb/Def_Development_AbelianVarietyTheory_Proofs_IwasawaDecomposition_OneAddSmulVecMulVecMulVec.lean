-- Prove2me | Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T07:01:45.274647+00:00
-- url     : https://prove2.me/theorems/a8eb84ac-a7f7-5e11-a30c-4ce58f762085
-- title:
--   One Add Smul Vec Mul Vec Mul Vec
-- statement:
--   Definitions and structural lemmas for One Add Smul Vec Mul Vec Mul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulVecMulVecMulVec.lean

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.UnipKill
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
section herm
variable (G : Matrix (Fin N) (Fin N) E)
end herm
def rk1 (G : Matrix (Fin N) (Fin N) E) (u v : Fin N → E) : Matrix (Fin N) (Fin N) E :=
  Matrix.of fun a b => u a * ∑ k, G b k * cc (v k)
def IsIsom (G : Matrix (Fin N) (Fin N) E) (A : Matrix (Fin N) (Fin N) E) : Prop :=
  ∀ x y, herm G (A.mulVec x) (A.mulVec y) = herm G x y
def IsSkew (G : Matrix (Fin N) (Fin N) E) (A : Matrix (Fin N) (Fin N) E) : Prop :=
  ∀ x y, herm G (A.mulVec x) y = - herm G x (A.mulVec y)
variable (G : Matrix (Fin N) (Fin N) E)
end
end GlobalTheory.UnipKill


