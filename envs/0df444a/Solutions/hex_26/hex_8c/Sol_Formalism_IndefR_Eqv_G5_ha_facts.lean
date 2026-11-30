-- Prove2me | solution 1 for Formalism.IndefR.Eqv.G5.ha_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:49:38.524155+00:00
-- url     : https://prove2.me/submissions/abceeef7-271e-4eb4-8ecc-1540c725bcf4

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_96.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicIntegersCompact_IsCompactAdicCompletionIntegers
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Theorems.hex_89.hex_cf.Thm_Formalism_IndefR_Eqv_G5_tens_facts
import Theorems.hex_82.hex_d7.Thm_Formalism_IndefR_Eqv_G5_sigR_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct ENNReal RestrictedProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.G5
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace Formalism.IndefR.Eqv.G5
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] (hE : Module.finrank F E = 2)
    (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) :
    IsTopologicalGroup (HA R σ J) ∧ T2Space (HA R σ J) ∧ LocallyCompactSpace (HA R σ J) ∧
      SecondCountableTopology (HA R σ J) ∧ BorelSpace (HA R σ J) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := tens_facts (E := E) R hE
  have : T2Space (Matrix (Fin M) (Fin M) (R ⊗[F] E)) :=
    inferInstanceAs (T2Space (Fin M → Fin M → R ⊗[F] E))
  have : LocallyCompactSpace (Matrix (Fin M) (Fin M) (R ⊗[F] E)) :=
    inferInstanceAs (LocallyCompactSpace (Fin M → Fin M → R ⊗[F] E))
  have : SecondCountableTopology (Matrix (Fin M) (Fin M) (R ⊗[F] E)) :=
    inferInstanceAs (SecondCountableTopology (Fin M → Fin M → R ⊗[F] E))
  have : SecondCountableTopology (Matrix (Fin M) (Fin M) (R ⊗[F] E))ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.isInducing.secondCountableTopology
  have : SecondCountableTopology (GL (Fin M) (R ⊗[F] E)) :=
    Units.isEmbedding_embedProduct.isInducing.secondCountableTopology
  have hcl : IsClosed (HR R σ J : Set (GL (Fin M) (R ⊗[F] E))) := by
    have hv : Continuous (fun g : GL (Fin M) (R ⊗[F] E) => (g : Matrix (Fin M) (Fin M) (R ⊗[F] E))) :=
      Units.continuous_val
    have hc : Continuous (fun g : GL (Fin M) (R ⊗[F] E) =>
        Formalism.UG.cT (sigR R σ) (g : Matrix (Fin M) (Fin M) (R ⊗[F] E)) * JR R J *
          (g : Matrix (Fin M) (Fin M) (R ⊗[F] E))) := by
      unfold Formalism.UG.cT
      exact (((hv.matrix_map (sigR_continuous R σ)).matrix_transpose).matrix_mul
        continuous_const).matrix_mul hv
    exact isClosed_eq hc continuous_const
  have hLC : LocallyCompactSpace (HR R σ J) := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  exact ⟨inferInstanceAs (IsTopologicalGroup (HR R σ J)), inferInstanceAs (T2Space (HR R σ J)), hLC,
    (IsInducing.subtypeVal (t := (HR R σ J : Set (GL (Fin M) (R ⊗[F] E))))).secondCountableTopology, ⟨rfl⟩⟩
end Formalism.IndefR.Eqv.G5
