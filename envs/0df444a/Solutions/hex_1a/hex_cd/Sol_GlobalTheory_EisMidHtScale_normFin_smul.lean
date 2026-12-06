-- Prove2me | solution 1 for GlobalTheory.EisMidHtScale.normFin_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:03.219589+00:00
-- url     : https://prove2.me/submissions/803ec10c-dd39-41fa-9cf6-beadc234eefd

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLatt
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_ff.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariant
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_Doubling_absEv_apply
import Theorems.hex_ab.hex_20.Thm_GlobalTheory_Doubling_absEw_apply
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.EisMidHtScale
open GlobalTheory.Doubling (absEv absEw absE_apply absEv_apply absEw_apply unitFin unitInf finite_mulSupport_absEv absE_inclR)
open GlobalTheory.EisMidHt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.EisMidHtScale
theorem _root_.solution (L : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) (U : (Fv F v ⊗[F] E)ˣ)
    (u : Fin n → Fv F v ⊗[F] E) :
    GlobalTheory.EisMidHt.normFin F L v ((U : Fv F v ⊗[F] E) • u) = absEv F E v U * GlobalTheory.EisMidHt.normFin F L v u := by
  have hS : {c | ∃ l : (Fv F v ⊗[F] E)ˣ, ((l⁻¹ : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) • ((U : Fv F v ⊗[F] E) • u) ∈
      latLoc F L v ∧ c = absEv F E v l} = (fun x => absEv F E v U * x) ''
      {c | ∃ l : (Fv F v ⊗[F] E)ˣ, ((l⁻¹ : (Fv F v ⊗[F] E)ˣ) : Fv F v ⊗[F] E) • u ∈ latLoc F L v ∧ c = absEv F E v l} := by
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨absEv F E v (U⁻¹ * l), ⟨U⁻¹ * l, ?_, rfl⟩, ?_⟩
      · convert hl using 1
        rw [smul_smul, mul_inv_rev, inv_inv, Units.val_mul]
      · show absEv F E v U * absEv F E v (U⁻¹ * l) = absEv F E v l
        rw [← map_mul, mul_inv_cancel_left]
    · rintro ⟨y, ⟨l, hl, rfl⟩, rfl⟩
      refine ⟨U * l, ?_, by rw [map_mul]⟩
      convert hl using 1
      rw [smul_smul, ← Units.val_mul, mul_inv_rev, inv_mul_cancel_right]
  unfold GlobalTheory.EisMidHt.normFin
  rw [hS, sInf_image', sInf_eq_iInf', NNReal.mul_iInf]
end GlobalTheory.EisMidHtScale
