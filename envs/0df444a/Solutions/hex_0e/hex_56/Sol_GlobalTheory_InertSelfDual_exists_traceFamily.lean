-- Prove2me | solution 1 for GlobalTheory.InertSelfDual.exists_traceFamily
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:08:15.186133+00:00
-- url     : https://prove2.me/submissions/c1e5cb88-faef-4190-98c4-642793fbd5dc

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_07.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeInertPlaceSelfDual
import Theorems.hex_3a.hex_a2.Thm_GlobalTheory_AdelicU_SelfDual_exists_dualFamily_integers
import Theorems.hex_e6.hex_58.Thm_GlobalTheory_InertSelfDual_mem_of_trace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertSelfDual
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution [Algebra.Unramified (𝓞 F) (𝓞 E)] :
    ∃ (k : ℕ) (s c : Fin k → 𝓞 E), ∀ e : E, ∑ i, Algebra.trace F E ((c i : E) * e) • (s i : E) = e := by
  obtain ⟨k, s, φ, hφ, hsum⟩ := GlobalTheory.AdelicU.SelfDual.exists_dualFamily_integers (F := F) (E := E)
  let D := LinearMap.BilinForm.toDual (Algebra.traceForm F E) (traceForm_nondegenerate F E)
  have hD : ∀ j x, Algebra.trace F E (D.symm (φ j) * x) = φ j x := fun j x => by
    have := LinearMap.BilinForm.apply_toDual_symm_apply (B := Algebra.traceForm F E)
      (hB := traceForm_nondegenerate F E) (φ j) x
    rw [Algebra.traceForm_apply] at this
    exact this
  have hc : ∀ j, D.symm (φ j) ∈ (algebraMap (𝓞 E) E).range := fun j =>
    mem_of_trace _ fun a => by rw [hD]; exact hφ a j
  choose c hc' using hc
  refine ⟨k, s, c, fun e => ?_⟩
  conv_rhs => rw [← hsum e]
  refine Finset.sum_congr rfl fun j _ => ?_
  show Algebra.trace F E (algebraMap (𝓞 E) E (c j) * e) • _ = _
  rw [hc', hD]
