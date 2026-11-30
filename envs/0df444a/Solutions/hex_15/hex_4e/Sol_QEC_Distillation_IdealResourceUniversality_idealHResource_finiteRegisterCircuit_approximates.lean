-- Prove2me | solution 1 for QEC.Distillation.IdealResourceUniversality.idealHResource_finiteRegisterCircuit_approximates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T21:44:06.420844+00:00
-- url     : https://prove2.me/submissions/2e7a1990-3ca5-4b98-9fa5-78cee0272d9a

import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_18.hex_94.Def_QEC_Distillation_Universality_HAngleUniversality
import Definitions.hex_19.hex_53.Def_QEC_Distillation_Universality_HResourcePhase
import Definitions.hex_c2.hex_c2.Def_QEC_Distillation_Injection_PhaseInjection
import Definitions.hex_c4.hex_c0.Def_QEC_Distillation_Universality_TPhaseGeneratedUniversality
import Definitions.hex_72.hex_db.Def_QEC_Distillation_Universality_TResourcePhase
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Theorems.hex_96.hex_ea.Thm_QEC_Distillation_IdealResourceUniversality_hResource_projectivelyGeneratedDense
import Theorems.hex_1a.hex_1c.Thm_QEC_Distillation_FiniteRegisterUniversality_FiniteRegisterCircuit_finiteRegisterCircuit_approximates_of_projectivelyGeneratedDense


set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.IdealResourceUniversality
open QEC.Semantics
open QEC.Semantics.Qubit
open GeneratedUniversality
open OneQubitMagic
open PhaseInjection
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators
namespace QEC.Distillation.IdealResourceUniversality
theorem _root_.solution
    {Wire : Type} [Fintype Wire] [DecidableEq Wire]
    (circuit : FiniteRegisterCircuit Wire)
    (precision : Real) (hprecision : 0 < precision) :
    ApproximatesModuloPhase
      (finiteRegisterGenerators (Wire := Wire) hResourceGenerators)
      circuit.unitary precision :=
  finiteRegisterCircuit_approximates_of_projectivelyGeneratedDense
    hResourceGenerators hResource_projectivelyGeneratedDense
    circuit precision hprecision
end QEC.Distillation.IdealResourceUniversality
