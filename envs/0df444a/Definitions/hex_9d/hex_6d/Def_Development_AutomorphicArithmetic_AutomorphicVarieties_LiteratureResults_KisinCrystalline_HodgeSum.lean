-- Prove2me | Definitions.hex_9d.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_HodgeSum
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_HodgeSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T03:12:12.275674+00:00
-- url     : https://prove2.me/theorems/9d6d3275-2866-5dd2-8464-9ee5bae0d11b
-- title:
--   Hodge Sum
-- statement:
--   Definitions and structural lemmas for Hodge Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KisinCrystalline/HodgeSum.lean

import Definitions.hex_04.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinDefs
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit UpperTheory.V.Published
namespace UpperTheory.V.Lit.HodgeFiltrationSum
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
section Lin
variable {Q W : Type} [Field Q] [AddCommGroup W] [Module Q W]
end Lin
variable {l : ℕ} [Fact l.Prime] {A V : Type} [CommRing A] [Algebra ℚ_[l] A] [AddCommGroup V] [Module A V]
  [Module ℚ_[l] V] [IsScalarTower ℚ_[l] A V]
end UpperTheory.V.Lit.HodgeFiltrationSum


