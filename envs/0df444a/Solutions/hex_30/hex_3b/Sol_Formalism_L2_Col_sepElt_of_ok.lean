-- Prove2me | solution 1 for Formalism.L2.Col.sepElt_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:45:56.61619+00:00
-- url     : https://prove2.me/submissions/289eab35-8d0f-4b8d-abd1-d1501e7257cc

import Mathlib
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) : SepElt (Pr.vT u) (cO X.E (Pr.piT u)) where
  conj P := by
    rw [cO_cO]
    exact decoFin_mem_of_mem_divs P.2
  off P := conj_piT_notMem hPr u P
end Formalism.L2.Col
