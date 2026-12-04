-- Prove2me | solution 1 for Formalism.L2.Col.diaOp_mem_ColRamV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:52:47.54232+00:00
-- url     : https://prove2.me/submissions/3fbc02a5-3e7f-4b9c-8523-97e0442d576a

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Theorems.hex_49.hex_38.Thm_Formalism_L2_Col_diaG_comm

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) (j : ℕ) (P : {P // P ∈ Pr.vT u}) (c : (𝓞 X.E ⧸ P.1.asIdeal)ˣ)
    {φ : ColV W Ch u j} (hφ : φ ∈ ColRamV W Ch u j) : diaOp W Ch u j P c φ ∈ ColRamV W Ch u j :=
  mem_ColRamV_of_comm W Ch u j (A := diaOp W Ch u j P c) (fun c' => diaG_comm _ _ _ c') hφ
end Formalism.L2.Col
