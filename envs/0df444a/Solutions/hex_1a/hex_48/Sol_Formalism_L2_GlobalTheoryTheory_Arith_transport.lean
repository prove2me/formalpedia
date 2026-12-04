-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Arith.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:12:49.39515+00:00
-- url     : https://prove2.me/submissions/746dbd70-e526-4f8d-9654-080a0bd030c0

import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_47.hex_6b.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ChainLatticeSizesModelEventually
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_a0.hex_41.Def_Development_AutomorphicArithmetic_ConductorsKronecker_kronecker
import Definitions.hex_ee.hex_30.Def_Development_AutomorphicArithmetic_ConductorsKronecker_InertiaD
import Definitions.hex_e5.hex_5a.Def_Development_AutomorphicArithmetic_ConductorsKronecker_IsInertIff
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_38.hex_ee.Def_Formalism_LocalToGlobal_GlobalTheory_ArithP
import Theorems.hex_7e.hex_45.Thm_Formalism_L2_GlobalTheoryTheory_Arith_Sc_datumOf
import Theorems.hex_d5.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_Arith_eta_datumOf
import Theorems.hex_33.hex_f2.Thm_Formalism_L2_GlobalTheoryTheory_Arith_ins_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_ca.hex_80.Thm_UpperTheory_GL_kronecker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Arith
variable {D : D7} {L : SizeData₂ D} {Del h0 : ℕ} {X : G.Inst D L} {C : Cst}
namespace Formalism.L2.GlobalTheoryTheory.Arith
theorem _root_.solution {α : Sort*} (hT : InstanceCompatible X C.K C.Ce Del h0) (Φ : ∀ S η : ℝ, Ins (mkB D L S η) → α) :
    Φ (datumOf D L Del h0).Sc (datumOf D L Del h0).eta (ins _ C.K C.Ce) = Φ L.Sc L.etaSz (insOf X) := by
  have key : ∀ S η, S = L.Sc → η = L.etaSz →
      Φ S η (ins _ C.K C.Ce) = Φ L.Sc L.etaSz (ins _ C.K C.Ce) := by
    rintro _ _ rfl rfl; rfl
  rw [key _ _ (Sc_datumOf hT) (eta_datumOf hT)]
  exact congrArg _ (ins_eq hT)
end Formalism.L2.GlobalTheoryTheory.Arith
