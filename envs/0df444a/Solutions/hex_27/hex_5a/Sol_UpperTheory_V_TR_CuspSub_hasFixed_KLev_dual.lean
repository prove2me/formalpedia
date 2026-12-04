-- Prove2me | solution 1 for UpperTheory.V.TR.CuspSub.hasFixed_KLev_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:45:10.404685+00:00
-- url     : https://prove2.me/submissions/630bd6b2-07c3-4482-95f4-6333f3b0bc26

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_f4.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RDual2
import Theorems.hex_67.hex_f3.Thm_UpperTheory_V_TR_CuspSub_hasFixed_dual
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_ca.hex_7e.Thm_UpperTheory_V_InvT_invT_mem_KLev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.CuspRep Formalism.L2.Host
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
open InvT
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
open UpperTheory.V.TR.CuspSub
variable (π : CuspSub E a)
variable {π} {π' : CuspSub E a}
namespace UpperTheory.V.TR.CuspSub
theorem _root_.solution {M : ℕ} (h : Af.HasFixed π.finPart (Af.KLev E a M)) :
    Af.HasFixed π.dual.finPart (Af.KLev E a M) := hasFixed_dual (fun _ => invT_mem_KLev) h
end UpperTheory.V.TR.CuspSub
