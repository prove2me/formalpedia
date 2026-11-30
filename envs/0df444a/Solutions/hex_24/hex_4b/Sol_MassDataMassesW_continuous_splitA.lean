-- Prove2me | solution 1 for MassDataMassesW.continuous_splitA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:04:24.15908+00:00
-- url     : https://prove2.me/submissions/9e41f25f-f72c-4ec3-b706-feae1d7a168e

import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Definitions.hex_68.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousSplitA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW
open MeasureTheory NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.BasicNotions
namespace MassDataMassesW
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : Continuous (splitA σ J) := by
  unfold splitA
  rw [MonoidHom.coe_prod]
  refine Continuous.prodMk ?_ ?_
  · have hφ : Continuous (tensMap (E := E) (fstA F)) := by
      have hsm : ∀ (a : AF F) (x : TensorProduct F (AF F) E),
          tensMap (E := E) (fstA F) (a • x) = (fstA F a) • tensMap (E := E) (fstA F) x := by
        intro a x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
      have hc : Continuous (fstA F : AF F → Ainf F) := continuous_fst
      haveI : IsModuleTopology (AF F) (TensorProduct F (AF F) E) := ⟨rfl⟩
      haveI : IsModuleTopology (Ainf F) (TensorProduct F (Ainf F) E) := ⟨rfl⟩
      have key : Continuous (fun p : AF F × TensorProduct F (Ainf F) E => (fstA F p.1) • p.2) :=
        continuous_smul.comp ((hc.comp continuous_fst).prodMk continuous_snd)
      letI : Module (AF F) (TensorProduct F (Ainf F) E) :=
        Module.compHom _ (fstA F).toRingHom
      haveI : ContinuousSMul (AF F) (TensorProduct F (Ainf F) E) := ⟨key⟩
      let f : TensorProduct F (AF F) E →ₗ[AF F] TensorProduct F (Ainf F) E :=
        { toFun := tensMap (E := E) (fstA F)
          map_add' := map_add _
          map_smul' := hsm }
      exact IsModuleTopology.continuous_of_linearMap f
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    constructor
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_map hφ
    · exact (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_map hφ
  · have hφ : Continuous (tensMap (E := E) (sndA F)) := by
      have hsm : ∀ (a : AF F) (x : TensorProduct F (AF F) E),
          tensMap (E := E) (sndA F) (a • x) = (sndA F a) • tensMap (E := E) (sndA F) x := by
        intro a x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
      have hc : Continuous (sndA F : AF F → Af F) := continuous_snd
      haveI : IsModuleTopology (AF F) (TensorProduct F (AF F) E) := ⟨rfl⟩
      haveI : IsModuleTopology (Af F) (TensorProduct F (Af F) E) := ⟨rfl⟩
      have key : Continuous (fun p : AF F × TensorProduct F (Af F) E => (sndA F p.1) • p.2) :=
        continuous_smul.comp ((hc.comp continuous_fst).prodMk continuous_snd)
      letI : Module (AF F) (TensorProduct F (Af F) E) :=
        Module.compHom _ (sndA F).toRingHom
      haveI : ContinuousSMul (AF F) (TensorProduct F (Af F) E) := ⟨key⟩
      let f : TensorProduct F (AF F) E →ₗ[AF F] TensorProduct F (Af F) E :=
        { toFun := tensMap (E := E) (sndA F)
          map_add' := map_add _
          map_smul' := hsm }
      exact IsModuleTopology.continuous_of_linearMap f
    apply Continuous.subtype_mk
    rw [Units.continuous_iff]
    constructor
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_map hφ
    · exact (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_map hφ
end MassDataMassesW
