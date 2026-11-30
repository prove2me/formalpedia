-- Prove2me | Definitions.hex_3a.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DetAsm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DetAsm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:47:47.88768+00:00
-- url     : https://prove2.me/theorems/3ab72fec-6a38-5522-a984-25e9e9bc86cd
-- title:
--   Det Asm
-- statement:
--   Definitions and structural lemmas for Det Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/DetAsm.lean

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_a5.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DetAlg
import Definitions.hex_08.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_MapSpan
import Definitions.hex_57.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ConstantAndLinearPartsZeroOfMem
import Definitions.hex_66.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_W1sMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
section Mp
variable {A B : Type} [CommRing A] [CommRing B] {n a : ℕ} (f : A →+* B)
variable {f}
variable {g : ℕ} (P Q : Matrix (Fin n) (Fin n) (DD A g)) (c : A)
end Mp


