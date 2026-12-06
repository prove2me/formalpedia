-- Prove2me | solution 2 for GlobalTheory.WildCycGen.ex_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:45.458011+00:00
-- url     : https://prove2.me/submissions/534f0bd5-0578-479b-89c9-d6fd234fff46

import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CycZBridge
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixOfStabilizerTrivial
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_16.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWildInertiaGeneratingCyclotomicValue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
noncomputable section
open GlobalTheory GlobalTheory.WildCycGen
namespace GlobalTheory.WildCycGen
theorem _root_.solution {l : ℕ} (hl : l.Prime) (k : ℕ) :
    (k.factorial / l ^ (k.factorial).factorization l) ∣ ex hl k :=
  Nat.modEq_zero_iff_dvd.1 (Nat.chineseRemainder (Nat.Coprime.pow_left (k + 1)
    (Nat.coprime_ordCompl hl (Nat.factorial_ne_zero k))) 1 0).2.2
end GlobalTheory.WildCycGen
