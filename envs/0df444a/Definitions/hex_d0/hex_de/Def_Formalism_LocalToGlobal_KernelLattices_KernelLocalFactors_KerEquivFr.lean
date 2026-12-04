-- Prove2me | Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:36.084167+00:00
-- url     : https://prove2.me/theorems/d0de3ee0-05e7-5ea9-961b-df447717a6e5
-- title:
--   Ker Equiv Fr
-- statement:
--   Definitions and structural lemmas for Ker Equiv Fr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerEquivFr.lean

import Mathlib
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
section Frames
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Frames
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Chain
section PhiT
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end PhiT
end Formalism.L2.Ker


