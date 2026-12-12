-- Prove2me | solution 1 for GlobalTheory.FockTopA.eq_zero_of_above
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:04:17.944314+00:00
-- url     : https://prove2.me/submissions/210fe588-411c-4b37-839d-a215415a51e8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_97.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBMatchedThetaLocal
import Definitions.hex_9b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowIrreducibleEigenspaceSup
import Definitions.hex_69.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationAGlobalZetaIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.RealLift Formalism.BasicNotions.TH GlobalTheory.FockBridge GlobalTheory.FockBottom
open GlobalTheory GlobalTheory.FockTopA
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (D : Module.End ℂ V) (a : ℂ) {ι : Type} (f : ι → ℕ) (N : ι → Submodule ℂ V)
    (hN : ∀ i, N i ≤ D.eigenspace (a - f i)) {v : V} (hv : v ∈ ⨆ i, N i) (h : D v = (a + 1) • v) : v = 0 := by
  have hle : (⨆ i, N i) ≤ ⨆ i, D.eigenspace (a - f i) := iSup_mono hN
  have hv' := hle hv
  have hmem : v ∈ D.eigenspace (a + 1) := by
    rw [Module.End.mem_eigenspace_iff]; exact h
  have hind := Module.End.eigenspaces_iSupIndep D
  have hd : Disjoint (D.eigenspace (a + 1)) (⨆ i, D.eigenspace (a - f i)) := by
    refine (hind.disjoint_biSup (x := a+1) (y := {μ | ∃ i, μ = a - f i}) ?_).mono_right ?_
    · rintro ⟨i, hi⟩; have : (f i : ℂ) + 1 = 0 := by linear_combination hi
      have : ((f i + 1 : ℕ) : ℂ) = 0 := by push_cast; exact this
      exact absurd (Nat.cast_eq_zero.mp this) (Nat.succ_ne_zero _)
    · exact iSup_le fun i => le_iSup₂ (f := fun μ (_ : μ ∈ {μ | ∃ i, μ = a - f i}) => D.eigenspace μ) (a - f i) ⟨i, rfl⟩
  exact (Submodule.disjoint_def.mp hd) v hmem hv'

