-- Prove2me | Definitions.hex_aa.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_SubMulAddEpM
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_SubMulAddEpM
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:59:20.517792+00:00
-- url     : https://prove2.me/theorems/aa19b981-6fe2-5c89-9070-daa16e9b1e85
-- title:
--   Sub Mul Add Ep M
-- statement:
--   Definitions and structural lemmas for Sub Mul Add Ep M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/SubMulAddEpM.lean

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.Alg UpperTheory.V.W
namespace UpperTheory.V.Pa.Det
section Ep
variable {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g n : ℕ}
end Ep
section Rho
variable {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x : NP F n) (X : Type) [CommRing X] [Algebra x.A X]
variable {x} (k : Kap x)
end Rho
end UpperTheory.V.Pa.Det
open IsLocalRing UpperTheory.V.Pa


