-- Prove2me | Definitions.hex_de.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InclEMemTensInt
-- name    : Formalism_LocalToGlobal_GlobalTheory_BlockActions_InclEMemTensInt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:11:02.098518+00:00
-- url     : https://prove2.me/theorems/de876561-842a-407e-abc4-12b54d416c3f
-- title:
--   Incl EMem Tens Int
-- statement:
--   Definitions and structural lemmas for Incl EMem Tens Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/InclEMemTensInt.lean

import Definitions.hex_ab.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LatSOfMem
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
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
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
section Decomp
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R] (S₂ : Subring R)
def TQ {m : ℕ} (b : Fin m → 𝓞 E) (s : E ⊗[F] R) : Prop :=
  ∃ r : Fin m → R, (∀ j, r j ∈ S₂) ∧ s = ∑ j, algebraMap (𝓞 E) E (b j) ⊗ₜ[F] r j
variable {R S₂}
end Decomp
end Formalism.L2.GlobalTheoryTheory.Br


