-- Prove2me | solution 1 for GlobalTheory.CuspRep.RankOne.ofChar_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:38:50.920136+00:00
-- url     : https://prove2.me/submissions/2a86d46e-f8ab-437d-9851-f7f5fa483154

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIndexUnitIdlSup
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_CuspRep_RankOne_exists_eq_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.RankOne
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.RankOne
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E],
    Function.Bijective (CG.ofChar : HChar E → CG E 1) := by
  intro E _ _ _
  refine ⟨CG.ofChar_injective, fun σ => ?_⟩
  induction σ using Quotient.inductionOn with
  | h π =>
    obtain ⟨χ, h⟩ := exists_eq_twist π
    exact ⟨χ, congrArg CG.mk h⟩
end GlobalTheory.CuspRep.RankOne
