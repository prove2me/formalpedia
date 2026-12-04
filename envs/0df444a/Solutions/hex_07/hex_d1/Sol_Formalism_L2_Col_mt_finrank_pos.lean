-- Prove2me | solution 1 for Formalism.L2.Col.mt_finrank_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:17:26.571218+00:00
-- url     : https://prove2.me/submissions/34dffc46-a727-41c5-8067-82db45e06716

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_30.hex_36.Thm_P2M_Formalism_L2_Col_mt_finrank_pos__798bdba0a01f
import Theorems.hex_16.hex_2e.Thm_Formalism_L2_Col_nz_lamV_even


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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hf : Even X.f) (hPr : Pr.Ok) (hCh : Ch.Ok) (hW : W.Ok)
    (he : ∀ j : Fin R.m, ∃ z : ℤ, ∑ τ, (W.row τ).e j = 2 * (z : ℚ)) (hg : ∀ i, 2 * X.f + 1 < Pr.g i)
    (hξ : XiSign Pr sel (mu : Chr X.F X.E X.K)) (P : LevFam X.E X.K R.r Pr.vGs) (hP : ∀ w, (P w).H ≤ HU _ R.r)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ R.m) : 0 < finrank X.K (MtV W Ch sel mu P j) :=
  mt_finrank_pos' W Ch sel mu hX hPr hCh hW hg hξ P hP j hj1 hj2 (fun a ha => nz_lamV_even hW hf he hj1 hj2 a ha)
end Formalism.L2.Col
