-- Prove2me | solution 1 for Formalism.L2.Col.range_ramIncl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:39:05.40518+00:00
-- url     : https://prove2.me/submissions/9f16371f-d688-45c6-bf2c-f7edcd94357b

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas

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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) : LinearMap.range (ramIncl W Ch u) = MramV W Ch u :=
  Submodule.range_subtype _
end Formalism.L2.Col
