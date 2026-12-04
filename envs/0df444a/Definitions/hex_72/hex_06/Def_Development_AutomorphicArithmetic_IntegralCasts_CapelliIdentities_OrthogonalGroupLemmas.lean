-- Prove2me | Definitions.hex_72.hex_06.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrthogonalGroupLemmas
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OrthogonalGroupLemmas
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:01:44.380694+00:00
-- url     : https://prove2.me/theorems/72060b33-6d89-554c-b8bb-27d8e64922cd
-- title:
--   Orthogonal Group Lemmas
-- statement:
--   Definitions and structural lemmas for Orthogonal Group Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OrthogonalGroupLemmas.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_94.hex_97.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ClosureSpanCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem UpperTheory.Reformulated.B.OrthogonalGroupLemmas.aux1 :
    ∀ (F : Type) [inst : Field F] [inst_1 : NumberField F] {a b : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F},
      a ∈
          {a : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F |
            GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F a = (0 : NumberField.mixedEmbedding.mixedSpace F) ∧
              ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
                (GlobalTheory.AdelicU.evFin F v : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) a ∈
                  IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v} →
        b ∈
            {a : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F |
              GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F a = (0 : NumberField.mixedEmbedding.mixedSpace F) ∧
                ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
                  (GlobalTheory.AdelicU.evFin F v : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) a ∈
                    IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v} →
          GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (a + b) = (0 : NumberField.mixedEmbedding.mixedSpace F) ∧
            ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
              (GlobalTheory.AdelicU.evFin F v : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) (a + b) ∈
                IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v := by
  intro F _ _ a b ha hb
  refine ⟨?_, fun v => ?_⟩
  · have h : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (a + b) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F a + GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F b :=
      map_add (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F) a.1 b.1
    rw [h, ha.1, hb.1, add_zero]
  · rw [map_add]
    exact add_mem (ha.2 v) (hb.2 v)
theorem UpperTheory.Reformulated.B.OrthogonalGroupLemmas.aux2 :
    ∀ (F : Type) [inst : Field F] [inst_1 : NumberField F],
      GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (0 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F) = (0 : NumberField.mixedEmbedding.mixedSpace F) ∧
        ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
          (GlobalTheory.AdelicU.evFin F v : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) (0 : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F) ∈
            IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v := by
  intro F _ _
  refine ⟨map_zero (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F), fun v => ?_⟩
  rw [map_zero]
  exact zero_mem _
theorem UpperTheory.Reformulated.B.OrthogonalGroupLemmas.aux3 :
    ∀ (F : Type) [inst : Field F] [inst_1 : NumberField F] {a : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F},
      a ∈
          {a : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F |
            GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F a = (0 : NumberField.mixedEmbedding.mixedSpace F) ∧
              ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
                (GlobalTheory.AdelicU.evFin F v : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) a ∈
                  IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v} →
        GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (-a) = (0 : NumberField.mixedEmbedding.mixedSpace F) ∧
          ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
            (GlobalTheory.AdelicU.evFin F v : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) (-a) ∈
              IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v := by
  intro F _ _ a ha
  refine ⟨?_, fun v => ?_⟩
  · have h : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F (-a) = -GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F a :=
      map_neg (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F) a.1
    rw [h, ha.1, neg_zero]
  · rw [map_neg]
    exact neg_mem (ha.2 v)
noncomputable def UpperTheory.Reformulated.B.OrthogonalGroupLemmas.Oh :
    (F : Type) → [inst : Field F] → [inst_1 : NumberField F] → AddSubgroup (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F) :=
    fun (F : Type) [inst : Field F] [inst_1 : NumberField F] ↦
      {
        carrier :=
          {a : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F |
            GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F a = (0 : NumberField.mixedEmbedding.mixedSpace F) ∧
              ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)),
                (GlobalTheory.AdelicU.evFin F v : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) a ∈
                  IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers F v},
        add_mem' := @UpperTheory.Reformulated.B.OrthogonalGroupLemmas.aux1 F inst inst_1, zero_mem' := UpperTheory.Reformulated.B.OrthogonalGroupLemmas.aux2 F,
        neg_mem' := @UpperTheory.Reformulated.B.OrthogonalGroupLemmas.aux3 F inst inst_1 : AddSubgroup (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF F) }


