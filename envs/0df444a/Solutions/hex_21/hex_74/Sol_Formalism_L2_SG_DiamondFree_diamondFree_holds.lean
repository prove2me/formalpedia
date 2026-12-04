-- Prove2me | solution 1 for Formalism.L2.SG.DiamondFree.diamondFree_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:23:30.217446+00:00
-- url     : https://prove2.me/submissions/8dd97891-4611-4719-9f0c-4f088f83be82

import Mathlib
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
import Theorems.hex_cf.hex_b3.Thm_Formalism_L2_SG_DiamondFree_diaFreeCols_holds
import Theorems.hex_e0.hex_fc.Thm_Formalism_L2_SG_DiamondFree_fixedDimCols_holds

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DiamondFree
open Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.SG.DiamondFree
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (u : Pr.Word) :
    IsDiamondFreeWord W Ch u :=
  ⟨diaFreeCols_holds W Ch hX hPr hbig u, fun P => fixedDimCols_holds W Ch hX hPr hbig u P⟩
end Formalism.L2.SG.DiamondFree
