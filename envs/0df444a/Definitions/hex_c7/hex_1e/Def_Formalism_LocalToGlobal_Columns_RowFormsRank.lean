-- Prove2me | Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
-- name    : Formalism_LocalToGlobal_Columns_RowFormsRank
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:47:23.248268+00:00
-- url     : https://prove2.me/theorems/c71eb36a-b60b-5153-b88a-45b5b1d67c58
-- title:
--   Row Forms Rank
-- statement:
--   Definitions and structural lemmas for Row Forms Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsRank.lean

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
section Gen
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
open Classical in

def GSD.orbFun (d : S.D) (v : S.V) (x : S.D) : S.V := if hx : ∃ g : S.G, g • d = x then S.ρ hx.choose v else 0
variable {S}
end Gen
section Rows
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
def RowsNonzero (P : LevFam X.E X.K R.r Pr.vGs) : Prop :=
  0 < finrank X.K (MtildeV W Ch sel mu P) ∧ ∀ j, 1 ≤ j → j ≤ R.m → 0 < finrank X.K (MtV W Ch sel mu P j)
end Rows
end Formalism.L2.Col


