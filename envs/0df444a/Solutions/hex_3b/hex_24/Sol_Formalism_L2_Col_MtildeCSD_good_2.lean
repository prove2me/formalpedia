-- Prove2me | solution 2 for Formalism.L2.Col.MtildeCSD_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:03:11.523962+00:00
-- url     : https://prove2.me/submissions/878c3a1f-da5a-456c-85dd-71dc8a521d7a

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Theorems.hex_b2.hex_6c.Thm_Formalism_L2_Col_mtilde_good
import Theorems.hex_ba.hex_11.Thm_Formalism_L2_Col_GFam_toCSDOf_good
import Theorems.hex_d8.hex_a7.Thm_Formalism_L2_Col_GSD_toCSDOf_good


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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (P : LevFam X.E X.K R.r Pr.vGs) (h : (mtildeGSD W Ch sel mu P).Ok) :
    (MtildeCSD W Ch sel mu P h).Good 1 := (mtildeGSD W Ch sel mu P).toCSDOf_good (mtilde_good W Ch sel mu hX P) _
end Formalism.L2.Col
