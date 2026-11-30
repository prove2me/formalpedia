-- Prove2me | solution 1 for GlobalTheory.CuspRep.eq_conjSrc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:32:02.437634+00:00
-- url     : https://prove2.me/submissions/688a9979-6811-4c71-bdce-858e813d89aa

import Mathlib
import Definitions.hex_bb.hex_0b.Def_Development_AutomorphicArithmetic_IntegralCasts_Imports
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a3.hex_b4.Thm_GlobalTheory_Mem_Chr_conjPl_symm_iff
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open scoped ContDiff
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.Mem.Chr
omit [IsTotallyComplex E]
namespace GlobalTheory.CuspRep
theorem _root_.solution {c : E ≃+* E} {v v' : HeightOneSpectrum (𝓞 E)} (h : ConjPl c v v') : v = conjSrc c v' :=
  (existsUnique_conjPl c.symm v').unique ((conjPl_symm_iff c _ _).2 h) ((conjPl_symm_iff c _ _).2 (conjPl_conjSrc c v'))
end GlobalTheory.CuspRep
