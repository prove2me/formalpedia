-- Prove2me | Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
-- name    : Formalism_LocalToGlobal_Columns_RowFormsRat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:48:02.704817+00:00
-- url     : https://prove2.me/theorems/3bb5a161-5da7-5839-ab0c-df25003c7169
-- title:
--   Row Forms Rat
-- statement:
--   Definitions and structural lemmas for Row Forms Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsRat.lean

import Mathlib
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
section Mat
variable {K : Type} [Field K]
end Mat
namespace CSDRat
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K)
end CSDRat
section GSDRat
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
end GSDRat
section Rows
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Rows
end Formalism.L2.Col


