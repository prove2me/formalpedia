-- Prove2me | solution 2 for Formalism.L2.Col.colVal_del_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:13:16.266812+00:00
-- url     : https://prove2.me/submissions/5d07e98d-5110-448a-bf6a-4b5884827eb0

import Mathlib
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_10.hex_b2.Def_Formalism_LocalToGlobal_Columns_ColFormsInst
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_5d.hex_09.Def_Formalism_LocalToGlobal_Columns_RamifiedOperatorsNonvacuous
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Theorems.hex_fa.hex_77.Thm_Formalism_L2_Col_nd_lattice_ne_bot
import Theorems.hex_07.hex_70.Thm_Formalism_L2_Col_colVal_isLattice
import Theorems.hex_5b.hex_e7.Thm_Formalism_L2_Col_CoefPk_V_nontrivial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host
variable {X : Fields}
variable {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) (j : ℕ) (d : DecoSet X.E (R.N j) (Pr.vT u) Pr.vGs) :
    (colGSD W Ch u j).Del d ≠ ⊥ := by
  have : Nontrivial (colGSD W Ch u j).V := (colVal W u j (Pr.vT u) Pr.vGs).V_nontrivial
  exact nd_lattice_ne_bot (colVal_isLattice W Ch u j d).2
end Formalism.L2.Col
