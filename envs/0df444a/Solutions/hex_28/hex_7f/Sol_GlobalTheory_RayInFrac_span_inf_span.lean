-- Prove2me | solution 1 for GlobalTheory.RayInFrac.span_inf_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:13.276969+00:00
-- url     : https://prove2.me/submissions/ad118212-0ce3-4203-a540-a99e23db0209

import Mathlib
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_cc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RangeLeRangeOfIsUnramifiedAt
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_f7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsApplyEqOfNormal
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_a0.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RayClassFieldInfModulusEqSupStatement
import Definitions.hex_c3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedAtOfIsUnramifiedInGaloisExtensionStatement
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootInRayClassFieldNatModulusStatement
import Definitions.hex_d8.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaloisRatComplexImageRayClassFieldStatement
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostImagQuadraticIsGaloisUnitsPmOneStatement
import Definitions.hex_d4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallCoeffFieldEmbeddingCompHostMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.SeriesTie GlobalTheory.FieldSize
open Formalism.L2.Host (embLL0)
open GlobalTheory GlobalTheory.RayInFrac
namespace GlobalTheory.RayInFrac
theorem _root_.solution {R : Type} [CommRing R] (c u v : ℕ) (h : u.Coprime v) :
    Ideal.span {((c * u : ℕ) : R)} ⊓ Ideal.span {((c * v : ℕ) : R)} = Ideal.span {((c * u * v : ℕ) : R)} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hx.1
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hx.2
    obtain ⟨A, B, hAB⟩ := Nat.isCoprime_iff_coprime.2 h
    have hAB' : (A : R) * u + (B : R) * v = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hAB
    refine Ideal.mem_span_singleton'.2 ⟨(A : R) * t + (B : R) * s, ?_⟩
    push_cast at hs ht ⊢
    linear_combination ((A : R) * u) * ht + ((B : R) * v) * hs + x * hAB'
  · refine le_inf ?_ ?_ <;> rw [Ideal.span_singleton_le_span_singleton]
    · exact ⟨(v : R), by push_cast; ring⟩
    · exact ⟨(u : R), by push_cast; ring⟩
end GlobalTheory.RayInFrac
