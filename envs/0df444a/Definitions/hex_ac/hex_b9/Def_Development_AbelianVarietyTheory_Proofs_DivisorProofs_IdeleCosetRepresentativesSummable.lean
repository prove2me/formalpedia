-- Prove2me | Definitions.hex_ac.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:37:16.738511+00:00
-- url     : https://prove2.me/theorems/acb9f9d1-8d63-50ec-846f-fc0c691c826d
-- title:
--   Idele Coset Representatives Summable
-- statement:
--   Definitions and structural lemmas for Idele Coset Representatives Summable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleCosetRepresentativesSummable.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IdeleTate.Count
open GlobalTheory.Doubling GlobalTheory.IdeleDecay
section Abstract
end Abstract
section Lattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F E) in

def bas : Module.Basis (Fin (Module.finrank F E)) (AF F) (AE F E) :=
  haveI : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  Algebra.TensorProduct.basis (AF F) (Module.finBasis F E)
variable (F) in

def intAd : Subring (AF F) :=
  ⨅ v : HeightOneSpectrum (𝓞 F), (v.adicCompletionIntegers F).toSubring.comap (evFin F v).toRingHom
variable (F E) in

def latG : AddSubgroup (AE F E) :=
  ⨅ i, (intAd F).toAddSubgroup.comap ((bas F E).coord i).toAddMonoidHom
variable (F E) in

def ord : Subring (AE F E) where
  carrier := {z | ∀ y ∈ latG F E, z * y ∈ latG F E}
  mul_mem' := fun {a b} ha hb y hy => by rw [mul_assoc]; exact ha _ (hb y hy)
  one_mem' := fun y hy => by rwa [one_mul]
  add_mem' := fun {a b} ha hb y hy => by rw [add_mul]; exact add_mem (ha y hy) (hb y hy)
  zero_mem' := fun y _ => by rw [zero_mul]; exact zero_mem _
  neg_mem' := fun {a} ha y hy => by rw [neg_mul]; exact neg_mem (ha y hy)
end Lattice
section Key
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def grp (u : (AE F E)ˣ) : AddSubgroup (𝓞 E) :=
  (latG F E).comap ((AddMonoidHom.mulLeft ((u⁻¹ : (AE F E)ˣ) : AE F E)).comp
    ((inclR (F := F) (AF F)).comp (algebraMap (𝓞 E) E)).toAddMonoidHom)
def IsSmall (u : (AE F E)ˣ) : Prop :=
  ∀ x : E, ((u⁻¹ : (AE F E)ˣ) : AE F E) * inclR (F := F) (AF F) x ∈ latG F E → IsIntegral ℤ x
variable (F E) in

def natIdele (n : ℕ) (hn : 0 < n) : (AE F E)ˣ :=
  Units.map (inclR (F := F) (AF F)).toMonoidHom (Units.mk0 (n : E) (by exact_mod_cast hn.ne'))
end Key
end GlobalTheory.IdeleTate.Count


