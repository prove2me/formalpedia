-- Prove2me | solution 2 for Formalism.L2.Col.MtCSD_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:57:54.168256+00:00
-- url     : https://prove2.me/submissions/28dd53d2-c5f4-4c3b-b5c3-e5f414b9acfe

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Theorems.hex_48.hex_02.Thm_Formalism_L2_Col_mt_good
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
theorem _root_.solution (hX : X.Ok) (P : LevFam X.E X.K R.r Pr.vGs) (j : ℕ) (h : (mtGSD W Ch sel mu P j).Ok) :
    (MtCSD W Ch sel mu P j h).Good 1 := (mtGSD W Ch sel mu P j).toCSDOf_good (mt_good W Ch sel mu hX P j) _
end Formalism.L2.Col
