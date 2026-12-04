-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.family_statement_of_scaled_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:12:31.88675+00:00
-- url     : https://prove2.me/submissions/441fedf8-81e3-4592-b0ea-0817aa9b71a7

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Theorems.hex_c7.hex_61.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_scaled_lattice_nonzero_holds
import Theorems.hex_80.hex_c8.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_scaled_lattice_bound_holds
import Theorems.hex_a8.hex_6a.Thm_Formalism_MainNotions_DIV_closed_part_statement_holds
import Theorems.hex_e3.hex_d5.Thm_Formalism_MainNotions_PrimeDegreeVariant_stmtAtB_ofC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Proofs
theorem _root_.solution {ε : ℝ} (Fm : FamP ε) (YF : PrimeDegreeVariant.ProvF Fm) : PrimeDegreeVariant.FamilyPartBImplication Fm YF :=
  PrimeDegreeVariant.stmtAtB_ofC Fm YF Formalism.MainNotions.DIV.closed_part_statement_holds
    (fun x i => ScaledLatticeNorms.scaled_lattice_nonzero_holds (Fm.D x i))
    (fun x hx i C => ScaledLatticeNorms.scaled_lattice_bound_holds (YF x hx i) C)
end Formalism.MainNotions.DIV.Proofs
