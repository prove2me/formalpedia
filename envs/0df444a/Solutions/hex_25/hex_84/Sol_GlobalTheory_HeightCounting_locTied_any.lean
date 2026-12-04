-- Prove2me | solution 1 for GlobalTheory.HeightCounting.locTied_any
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:38.30257+00:00
-- url     : https://prove2.me/submissions/42b89424-dffc-4de6-9c1e-c01a9daba7d0

import Mathlib
import Definitions.hex_dd.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyAllIff
import Definitions.hex_45.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEqOneOfVEqZero
import Definitions.hex_b5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NTiedLocTiedOfBuilt
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_e0.hex_9c.Thm_GlobalTheory_LocArith_arithTied


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting
  NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.HeightCounting
namespace GlobalTheory.HeightCounting
theorem _root_.solution (D' : D7) : Nonempty (Formalism.L2.LocTied D') :=
  ⟨⟨fun l _ => GlobalTheory.LocArith.arithTied l (D'.loc l), fun i w hw => D'.nbr_ind i w hw,
    fun i w hw => D'.ntwbr_ind i w hw⟩⟩
end GlobalTheory.HeightCounting
