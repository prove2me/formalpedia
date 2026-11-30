-- Prove2me | Definitions.hex_57.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ConstantAndLinearPartsZeroOfMem
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ConstantAndLinearPartsZeroOfMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:10:21.122852+00:00
-- url     : https://prove2.me/theorems/57d41837-7983-5150-8dbb-711ef553974d
-- title:
--   Constant And Linear Parts Zero Of Mem
-- statement:
--   Definitions and structural lemmas for Constant And Linear Parts Zero Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/ConstantAndLinearPartsZeroOfMem.lean

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_aa.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_SubMulAddEpM
import Definitions.hex_66.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_W1sMem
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
section Comp
variable {A X : Type} [CommRing A] [CommRing X] [Algebra A X] {g n a : ℕ}
def aM (Z : Matrix (Fin n) (Fin n) (DD X g)) : Matrix (Fin n) (Fin n) X := Z.map DD.a
def epC (j : Fin g) (Z : Matrix (Fin n) (Fin n) (DD X g)) : Matrix (Fin n) (Fin n) X :=
  Z.map fun d => d.ep j
variable (P Q : Matrix (Fin n) (Fin n) (DD X g))
variable (M : Matrix (Fin n) (Fin n) A) (K : Fin g → Matrix (Fin n) (Fin n) X)
variable {N N' : Matrix (Fin n) (Fin n) X}
variable {M}
variable {P}
end Comp
end UpperTheory.V.Pa.Det
open IsLocalRing UpperTheory.V.Pa


