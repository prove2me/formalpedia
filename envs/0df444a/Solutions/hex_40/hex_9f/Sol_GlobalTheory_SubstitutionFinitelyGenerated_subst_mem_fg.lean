-- Prove2me | solution 1 for GlobalTheory.SubstitutionFinitelyGenerated.subst_mem_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:24.511485+00:00
-- url     : https://prove2.me/submissions/772452b1-0d8c-4f40-9341-6d90f984ff2a

import Mathlib
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_63.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsPairReading
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompat
import Definitions.hex_74.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHermitianLogUnitaryBlockDiagonal
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_e8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchimedeanCharExponentsConjOfHasInfExp
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_ae.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicRapidDecayOfMemAdelicSchwartzSpace
import Definitions.hex_0e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CtxExists
import Definitions.hex_42.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfThetaHeisenbergTranslates
import Definitions.hex_3e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubstMemFg
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_SubstitutionFinitelyGenerated_fg_of_vars
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d5.hex_14.Thm_GlobalTheory_OpTrace_finite_range
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SubstitutionFinitelyGenerated
namespace GlobalTheory.SubstitutionFinitelyGenerated
theorem _root_.solution : ∀ {D : Formalism.BasicNotions.D7} {a b : ℕ} (τ : Formalism.BasicNotions.Rows.Data.Tau (Formalism.BasicNotions.D7.what₂ D)) (ε : Fin a → Bool) (ε' : Fin b → Bool) (P : Formalism.IndefR.Links.PolF D b a), ∃ (V : Submodule ℂ (Formalism.IndefR.Links.PolF D b a)), Submodule.FG V ∧ ∀ (g : Matrix (Fin a) (Fin a) ℂ) (k : Matrix (Fin b) (Fin b) ℂ), (GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.subst τ ε ε' g k : Formalism.IndefR.Links.PolF D b a → Formalism.IndefR.Links.PolF D b a) P ∈ V := by
  intro D a b τ ε ε' P
  obtain ⟨V, hV, hV'⟩ := fg_of_vars
    (fun gk : Matrix (Fin a) (Fin a) ℂ × Matrix (Fin b) (Fin b) ℂ => GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.subst τ ε ε' gk.1 gk.2) (by
      intro v
      refine ⟨Submodule.span ℂ (insert (MvPolynomial.X v)
        (Set.range fun lm : Fin b × Fin a => MvPolynomial.X (τ, lm.1, lm.2))),
        Submodule.fg_span ((Set.finite_range _).insert _), fun gk => ?_⟩
      unfold GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.subst
      rw [MvPolynomial.aeval_X]
      by_cases hv : v.1 = τ
      · rw [if_pos hv]
        refine Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(l, m), rfl⟩)
      · rw [if_neg hv]
        exact Submodule.subset_span (Set.mem_insert _ _)) P
  exact ⟨V, hV, fun g k => hV' (g, k)⟩
end GlobalTheory.SubstitutionFinitelyGenerated
