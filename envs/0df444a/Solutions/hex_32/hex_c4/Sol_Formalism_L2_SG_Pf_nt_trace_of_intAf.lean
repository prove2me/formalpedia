-- Prove2me | solution 1 for Formalism.L2.SG.Pf.nt_trace_of_intAf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:25.968879+00:00
-- url     : https://prove2.me/submissions/fc105ddb-328d-4011-8b30-5ea47fdb7c52

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_64.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOp
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Theorems.hex_96.hex_f1.Thm_Formalism_L2_SG_Pf_trC_tmul
import Theorems.hex_2a.hex_d8.Thm_Formalism_L2_SG_Pf_nt_int_of_intAd
import Theorems.hex_cf.hex_f6.Thm_Formalism_L2_SG_Pf_intAf_le_range
import Theorems.hex_44.hex_2a.Thm_Formalism_L2_SG_Pf_trC_phi
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (a : I.E) (ha : Formalism.UG.inclE (F := I.F) (Af I.F) a ∈ IntAf I.F I.E) (x : 𝓞 I.E) :
    Algebra.trace I.F I.E ((x : I.E) * a) ∈ (algebraMap (𝓞 I.F) I.F).range := by
  obtain ⟨t, ht⟩ := intAf_le_range I ha
  have h := trC_phi I x t
  rw [ht] at h
  have e : trC I x (Formalism.UG.inclE (F := I.F) (Af I.F) a) = algebraMap I.F (Af I.F) (Algebra.trace I.F I.E ((x : I.E) * a)) := by
    show trC I x (a ⊗ₜ 1) = _
    rw [trC_tmul, Algebra.smul_def, mul_one]
  rw [e] at h
  exact nt_int_of_intAd I _ h
end Formalism.L2.SG.Pf
