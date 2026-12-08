-- Prove2me | Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
-- name    : Formalism_LocalToGlobal_Columns_OcbLevIsSym
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T02:02:13.356049+00:00
-- url     : https://prove2.me/theorems/d025488d-c4f0-5947-b3b3-9300ff75f5fb
-- title:
--   Ocb Lev Is Sym
-- statement:
--   Definitions and structural lemmas for Ocb Lev Is Sym, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/OcbLevIsSym.lean

import Definitions.hex_b6.hex_9f.Def_Formalism_LocalToGlobal_Columns_ReferenceKernelEquivOfLastComponent
import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
def FixESym : Prop :=
  ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (m2 : ℕ), R.m = m2 + 2 → FixE (R := R) (colLevSym Ch) m2
def OcbLevIsSym : Prop :=
  ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m) (m2 : ℕ), R.m = m2 + 2 → OcbLevIs Ch (colLevSym Ch) m2
end Formalism.L2.Col


