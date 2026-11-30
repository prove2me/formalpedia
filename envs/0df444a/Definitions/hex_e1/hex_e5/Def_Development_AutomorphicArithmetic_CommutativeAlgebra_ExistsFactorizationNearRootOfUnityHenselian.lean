-- Prove2me | Definitions.hex_e1.hex_e5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFactorizationNearRootOfUnityHenselian
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsFactorizationNearRootOfUnityHenselian
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:07:43.672915+00:00
-- url     : https://prove2.me/theorems/e1e5d967-bd72-55b0-9d54-b0de038eff82
-- title:
--   Exists Factorization Near Root Of Unity Henselian
-- statement:
--   Definitions and structural lemmas for Exists Factorization Near Root Of Unity Henselian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsFactorizationNearRootOfUnityHenselian.lean

import Mathlib
import Definitions.hex_df.hex_71.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GoodRoot
import Definitions.hex_02.hex_75.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsZeroOfLinearFormJacobianHenselian
import Definitions.hex_78.hex_bd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsPowerDecompositionOfRootOfUnity
import Definitions.hex_09.hex_f1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsTwoChartQuotientOfFiniteCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.Et
namespace UpperTheory.LinearFiltration
section
variable {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
end
section
variable {D : Type} [CommRing D] {n : ℕ}
def lin (c : D) (a : Fin n → D) : MvPolynomial (Fin n) D :=
  MvPolynomial.C c + ∑ i, MvPolynomial.C (a i) * MvPolynomial.X i
end
end UpperTheory.LinearFiltration
end


