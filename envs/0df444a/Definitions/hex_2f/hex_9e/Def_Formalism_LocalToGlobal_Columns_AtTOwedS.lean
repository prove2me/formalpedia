-- Prove2me | Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
-- name    : Formalism_LocalToGlobal_Columns_AtTOwedS
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:04:14.098898+00:00
-- url     : https://prove2.me/theorems/2f9ed08e-c150-50cf-bc4b-5d8809220b5c
-- title:
--   At TOwed S
-- statement:
--   Definitions and structural lemmas for At TOwed S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTOwedS.lean

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Theorems.hex_1b.hex_69.Thm_Formalism_L2_Col_Primes_Ok_piT_ne_zero
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Gen
end Gen
section Seen
variable {X : Fields} {Pr : Primes X}
theorem conjP_pullW_mem_vT_iff (hPr : Pr.Ok) (u : Pr.Word) (τ : X.Tau) (w : HeightOneSpectrum (𝓞 X.K)) :
    conjPrime₂ (pullW τ w) ∈ Pr.vT u ↔ X.embO τ (X.conjO (Pr.piT u)) ∈ w.asIdeal :=
  mem_divs (hPr.piT_ne_zero u) _
variable [Nonempty X.Tau]
variable {R : Ranks} (W : Wts X Pr.Word R)
end Seen
section Exist
variable {X : Fields} {Pr : Primes X}
end Exist
end Formalism.L2.Col


