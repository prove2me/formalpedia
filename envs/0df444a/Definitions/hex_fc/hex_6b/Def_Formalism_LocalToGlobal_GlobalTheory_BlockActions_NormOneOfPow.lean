-- Prove2me | Definitions.hex_fc.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormOneOfPow
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormOneOfPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:44:09.835939+00:00
-- url     : https://prove2.me/theorems/fc6b476e-3151-5341-b82b-16be8c5f7c18
-- title:
--   Norm One Of Pow
-- statement:
--   Definitions and structural lemmas for Norm One Of Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean

import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms
section Gen
variable {ι : Type} [Fintype ι] {n : ℕ}
def rowSubK {R : Type} [CommRing R] (o : ι → Matrix (Fin n) (Fin n) R) :
    MvPolynomial (ι × Fin n × Fin n) R →ₐ[R] MvPolynomial (ι × Fin n × Fin n) R :=
  aeval fun x => ∑ a', C (o x.1 x.2.1 a') * X (x.1, a', x.2.2)
end Gen
end Formalism.L2.GlobalTheoryTheory.Br


