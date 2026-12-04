-- Prove2me | solution 1 for GlobalTheory.InertDoubleCoset.inert_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:54:37.700154+00:00
-- url     : https://prove2.me/submissions/0363142b-48f0-43ba-aa4d-c798c0b78d53

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralFiniteAdelesTensorIffLocalOrdersStatement
import Definitions.hex_d4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitarStatement
import Definitions.hex_86.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabilisesCompletedLatticeIffLocalMatrixIntegralStatement
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisorsStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertAtOfUniqueUnramifiedPrimeStatement
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsComplexConjIsometryInertCompletionStatement
import Definitions.hex_ec.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTensorInertAdicCompletionStatement
import Definitions.hex_5b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMemIntegralUnitaryDoubleCosetOfGLnDoubleCStatement
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_04.hex_b7.Thm_GlobalTheory_PlaceComp_evF_finP_incl
import Theorems.hex_bd.hex_30.Thm_GlobalTheory_PlaceComp_mem_ordAt_iff
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_SelfDualGenus_locEmb_mem_locOrder_iff
import Theorems.hex_03.hex_4a.Thm_GlobalTheory_T_isInertAt_of_unique_unramified_prime
import Theorems.hex_f0.hex_43.Thm_GlobalTheory_T_mem_integralFiniteAdelesTensor_iff_localOrders


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InertDoubleCoset
open Formalism.UG
open scoped Matrix
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp GlobalTheory.SelfDualGenus
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
namespace GlobalTheory.InertDoubleCoset
theorem _root_.solution {v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))} {P : HeightOneSpectrum (𝓞 E)}
    {e : AF (maximalRealSubfield E) ⊗[maximalRealSubfield E] E} (he : IsIdemOf E v e)
    (hP : ∀ x : 𝓞 E, x ≠ 0 → (x ∈ P.asIdeal ↔
      finP (maximalRealSubfield E) E (e * inclR (AF (maximalRealSubfield E)) (x : E)⁻¹) ∉ intA (maximalRealSubfield E) E))
    (hu : ∃ x : 𝓞 (maximalRealSubfield E), ∃ y : 𝓞 E,
      (y : E) = algebraMap (maximalRealSubfield E) E (x : maximalRealSubfield E) ∧ y ∈ P.asIdeal ∧ y ∉ P.asIdeal ^ 2) :
    IsInertAt (maximalRealSubfield E) E v P := by
  refine GlobalTheory.T.isInertAt_of_unique_unramified_prime E v P (fun x hx => (hP x hx).trans (not_congr ?_)) hu
  rw [GlobalTheory.T.mem_integralFiniteAdelesTensor_iff_localOrders, ← locEmb_mem_locOrder_iff, ← mem_ordAt_iff]
  constructor
  · intro h
    have := h v
    rwa [map_mul, map_mul, he.2.1, one_mul, evF_finP_incl] at this
  · intro h w
    rw [map_mul, map_mul]
    by_cases hw : w = v
    · subst hw
      rw [he.2.1, one_mul, evF_finP_incl]
      exact h
    · rw [he.2.2 w hw, zero_mul]
      exact zero_mem _
end GlobalTheory.InertDoubleCoset
