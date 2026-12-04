-- Prove2me | solution 1 for Formalism.L2.SG.Pf.phiInt_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:17.586224+00:00
-- url     : https://prove2.me/submissions/5b1dc5be-7bb3-414c-9dec-ca0f8ea84da9

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Topology Formalism.MainNotions.S Matrix
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (o : 𝓞 I.E) (r : Formalism.UG.intAd I.F) :
    phiInt I (o ⊗ₜ r) = (o : I.E) ⊗ₜ[I.F] (r : Af I.F) := by
  rw [phiInt, Algebra.TensorProduct.productMap_apply_tmul]
  show (o : I.E) ⊗ₜ[I.F] (1 : Af I.F) * ((1 : I.E) ⊗ₜ[I.F] (r : Af I.F)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
end Formalism.L2.SG.Pf
