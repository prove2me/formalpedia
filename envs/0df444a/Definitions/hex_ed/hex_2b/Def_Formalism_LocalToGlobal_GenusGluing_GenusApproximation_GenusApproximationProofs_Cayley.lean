-- Prove2me | Definitions.hex_ed.hex_2b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_Cayley
-- name    : Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_Cayley
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:27.50228+00:00
-- url     : https://prove2.me/theorems/ed2b8c36-1728-5dcc-9a4c-0b90cc82cc0e
-- title:
--   Cayley
-- statement:
--   Definitions and structural lemmas for Cayley, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/Cayley.lean

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
section CayAlg
variable {A : Type} [CommRing A] {m : Type} [Fintype m] [DecidableEq m]
def IntM (S : Subring A) (Y : Matrix m m A) : Prop := ∀ i j, Y i j ∈ S
end CayAlg
section CayStep
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end CayStep
end Formalism.L2.GenusGluing.Gen


