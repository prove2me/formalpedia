-- Prove2me | Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
-- name    : Formalism_LocalToGlobal_Columns_RowFormsNZc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:46:20.545735+00:00
-- url     : https://prove2.me/theorems/0061516f-4793-52ea-9465-12eac6901b8c
-- title:
--   Row Forms NZc
-- statement:
--   Definitions and structural lemmas for Row Forms NZc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZc.lean

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
section One
variable (K : Type) [Field K] {n : ℕ}
end One
section All
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ}
def nzExt (lam : ι → DomWeight n) : VV K lam := ⟨extVV K lam, extVV_mem K lam⟩
end All
section Emb
variable {E : Type} [Field E] (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ} (emb : ι → E →+* K)
end Emb
end Formalism.L2.Col


