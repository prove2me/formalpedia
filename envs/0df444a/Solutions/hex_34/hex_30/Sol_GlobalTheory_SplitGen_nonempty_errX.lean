-- Prove2me | solution 1 for GlobalTheory.SplitGen.nonempty_errX
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:44:22.473797+00:00
-- url     : https://prove2.me/submissions/b2016868-7392-41c6-bd27-87b63a112602

import Mathlib
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ErrorDataOfNormGenerators
import Theorems.hex_42.hex_3c.Thm_GlobalTheory_SplitGen_exists_places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.EX GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.SplitGen
theorem solution : ∀ X : Stages, (∀ i, ∃ π : 𝓞 X.B.host.E, (π : X.B.host.E) ∈ X.B.host.K ∧
    (π : X.B.host.E) * X.B.host.conj (π : X.B.host.E) = (X.B.host.g i : X.B.host.E)) → Nonempty (ErrX X.toD7) := by
  intro X h
  choose pG hG1 hG2 using h
  choose pT hT1 hT2 hT3 using X.toD7.T_norm
  have hv : ∀ u, ∃ φ : (X.toD7.mem u).A.vT → HeightOneSpectrum (𝓞 X.toD7.host.F), Function.Injective φ ∧
      ∀ v, ((X.toD7.mem u).A.T : 𝓞 X.toD7.host.F) ∈ (φ v).asIdeal := by
    intro u
    letI := (X.toD7.mem u).A.vTFin
    refine exists_places X.toD7.host (X.toD7.mem u).A.T_prime ?_ _ (X.toD7.mem u).A.card_vT
    have h1 : (X.toD7.mem u).A.T = X.B.T u := X.C.A_T u
    rw [h1]
    exact X.B.T_cond u
  choose φ hφ1 hφ2 using hv
  exact ⟨⟨pG, hG1, hG2, pT, hT1, hT2, hT3, φ, hφ1, hφ2⟩⟩
