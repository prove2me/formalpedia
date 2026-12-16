-- Prove2me | Definitions.hex_1d.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaNonsplitIsotropicLine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaNonsplitIsotropicLine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:18:41.809029+00:00
-- url     : https://prove2.me/theorems/1d04fc00-4ac7-598d-8957-0f10bc955497
-- title:
--   Iwasawa Nonsplit Isotropic Line
-- statement:
--   Definitions and structural lemmas for Iwasawa Nonsplit Isotropic Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaNonsplitIsotropicLine.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_20.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFixesVacuumNonsplit
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameAdelicLatticeAtFinitePlaceOfInert
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceUnramifiedSkewSpace
import Definitions.hex_55.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHomFrameConjugationAtPlace
import Definitions.hex_25.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeStabilizerOfFrameConjIntegral
import Definitions.hex_04.hex_f1.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNormSurjectivity_MemMaxVAIff
import Definitions.hex_0f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNormSurjectivity_WittFN
import Definitions.hex_ee.hex_7d.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNormSurjectivity_WittHS
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_30.hex_c4.Thm_GlobalTheory_InertLocFrame_pre_spec
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_ae.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_SignAntidiagonal_smul_mem__5661bbd89423
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_e7.hex_2f.Thm_P2M_GlobalTheory_UnramSelfDual_smul_mem__cfd5fc8f3c8d
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.InertLineTrans
section Local
open Formalism.UG Formalism.IndefR.LocBrg
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
def intCols (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (n : ℕ) : Submodule (intL L) (Fin n → L) where
  carrier := {y | ∀ i, y i ∈ intL L}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun ha hb i => add_mem (ha i) (hb i)
  smul_mem' := fun c _ hy i => mul_mem c.2 (hy i)
end Local
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {L : Type} [Field L]
  {v : Pl F} {ι : L →+ AE F E}
open GlobalTheory.InertLocFrame
theorem iota_pre (him : ∀ z : AE F E, At (evFin F v) z ↔ ∃ x, ι x = z) (z : AE F E) :
    ι (pre ι (ι 1 * z)) = ι 1 * z :=
  pre_spec ι ((him _).1 fun u hu => by rw [← smul_mul_assoc, (him _).2 ⟨1, rfl⟩ u hu, zero_mul])
def proj (hinj : Function.Injective ι) (him : ∀ z : AE F E, At (evFin F v) z ↔ ∃ x, ι x = z)
    (hmul : ∀ x y, ι (x * y) = ι x * ι y) : AE F E →+* L where
  toFun z := pre ι (ι 1 * z)
  map_one' := hinj (by rw [iota_pre him, mul_one])
  map_zero' := hinj (by rw [iota_pre him, mul_zero, map_zero])
  map_add' a b := hinj (by rw [map_add, iota_pre him, iota_pre him, iota_pre him, mul_add])
  map_mul' a b := hinj (by
    rw [hmul, iota_pre him, iota_pre him, iota_pre him, mul_mul_mul_comm, ← hmul, mul_one])
variable (hinj : Function.Injective ι) (him : ∀ z : AE F E, At (evFin F v) z ↔ ∃ x, ι x = z)
  (hmul : ∀ x y, ι (x * y) = ι x * ι y)
end Adelic
section Alg
variable {L : Type} [Field L] {n : ℕ} (σ : L →+* L) (c : L) (T : Matrix (Fin n) (Fin n) L) (P : GL (Fin n) L)
end Alg
end GlobalTheory.InertLineTrans


