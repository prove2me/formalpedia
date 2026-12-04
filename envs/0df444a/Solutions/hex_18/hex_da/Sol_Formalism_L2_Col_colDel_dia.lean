-- Prove2me | solution 1 for Formalism.L2.Col.colDel_dia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:45:56.623964+00:00
-- url     : https://prove2.me/submissions/bb49362f-16ec-4603-b518-a28cb31caa9f

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Theorems.hex_94.hex_1c.Thm_Formalism_L2_Col_Deco_Lsh_dia
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m) (Ps : CharT X Pr)
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) (j : ℕ) (c : DiaG X.E (Pr.vT u)) (d : (colGSD W Ch u j).D) :
    (colGSD W Ch u j).Del (c • d) = (colGSD W Ch u j).Del d := by
  show delAtr X.emb (W.lamTrue u j) (d.1.dia c).Lsh = delAtr X.emb (W.lamTrue u j) d.1.Lsh
  rw [Deco.Lsh_dia]
end Formalism.L2.Col
