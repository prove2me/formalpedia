-- Prove2me | Definitions.hex_d8.hex_75.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivCOf
-- name    : Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivCOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T03:16:55.233188+00:00
-- url     : https://prove2.me/theorems/d875345c-5d6f-5dc0-981e-4114cdcfc1d6
-- title:
--   Xi Equiv COf
-- statement:
--   Definitions and structural lemmas for Xi Equiv COf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/XiEquivCOf.lean

import Mathlib
import Definitions.hex_10.hex_c5.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_XiEquivOf
import Definitions.hex_0a.hex_a6.Def_Formalism_LocalToGlobal_Columns_KernelEquivTrivialTuple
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
section Red
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (Gc : ChGlob X R.m) (Am : Amb X) (u : Pr.Word)
end Red
end Formalism.L2.Ker


