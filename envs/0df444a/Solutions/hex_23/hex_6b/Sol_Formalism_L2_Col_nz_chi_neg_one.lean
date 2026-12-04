-- Prove2me | solution 1 for Formalism.L2.Col.nz_chi_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:06:46.172219+00:00
-- url     : https://prove2.me/submissions/b5e4f4fc-0a20-4eea-8d10-3e7a32cfae49

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_2a.hex_4a.Thm_Formalism_L2_Col_nz_mem_vG
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem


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
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution {m : ℕ} {Ch : Chars X Pr m} (hPr : Pr.Ok) (hCh : Ch.Ok) (w : {w // w ∈ Pr.vGs}) (j : Fin m) :
    Ch.chi j w (-1) = 1 := by
  obtain ⟨i, hi⟩ := nz_mem_vG w.2
  obtain ⟨om, -, hom⟩ := hCh.chi_om i
  have hp : Fact (Pr.g i).Prime := ⟨hPr.g_prime i⟩
  have hg0 : ((Pr.g i : ℕ) : 𝓞 X.E ⧸ w.1.asIdeal) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.mpr (hPr.g_mem hi)
    rwa [map_natCast] at this
  have hval : (((-1 : (ZMod (Pr.g i))ˣ) : ZMod (Pr.g i))).val = Pr.g i - 1 := by
    rw [Units.val_neg, Units.val_one, ZMod.neg_val, if_neg one_ne_zero, ZMod.val_one]
  rw [hom w hi j (-1) (-1) (by
    rw [hval, Nat.cast_sub (hPr.g_prime i).one_le, hg0, Nat.cast_one, zero_sub, Units.val_neg, Units.val_one])]
  rw [pow_mul, ← map_pow, neg_one_sq, map_one, one_pow]
end Formalism.L2.Col
