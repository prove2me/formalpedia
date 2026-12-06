-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.IsUnitGen.trace_dual
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:31:39.253128+00:00
-- url     : https://prove2.me/submissions/8b837dd6-b470-4c66-af41-c2f9bbf3138e

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_83.hex_5c.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_cj_cj
import Theorems.hex_17.hex_37.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_delta_sq
import Theorems.hex_a9.hex_61.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_int_delta
import Theorems.hex_e0.hex_f2.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_int_gen
import Theorems.hex_40.hex_8c.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_int_iff
import Theorems.hex_fb.hex_8a.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_mem_of_mul_disc
import Theorems.hex_a7.hex_79.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_trace_eq
import Theorems.hex_17.hex_19.Thm_GlobalTheory_SgGlob_LocModel_int_cj
import Theorems.hex_f9.hex_56.Thm_P2M_GlobalTheory_SgGlob_LocModel_IsUnitGen_mem_of_int__de84c1242706
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [CommRing B] [Algebra K B]
open GlobalTheory.SgGlob.LocModel.IsUnitGen
variable {cj : B ≃ₐ[K] B} {θ : B} {t n : K} (h : IsUnitGen cj θ t n)
include h
theorem solution [CharZero K] (hr : Module.finrank K B = 2) (x : B) :
    (∀ y : B, IsIntegral 𝒪[K] y → Algebra.trace K B (x * y) ∈ 𝒪[K]) ↔ IsIntegral 𝒪[K] x := by
  constructor
  · intro hx
    obtain ⟨a, b, rfl⟩ := h.gen x
    rw [h.int_iff]
    have e1 := h.trace_eq hr ((algebraMap K B a + algebraMap K B b * θ) * (θ - cj θ))
    have e2 := h.trace_eq hr ((algebraMap K B a + algebraMap K B b * θ) * (cj θ * (θ - cj θ)))
    have f1 : Algebra.trace K B ((algebraMap K B a + algebraMap K B b * θ) * (θ - cj θ)) = b * (t ^ 2 - 4 * n) := by
      apply h.inj
      rw [e1, map_mul (algebraMap K B) b, ← h.delta_sq]
      simp only [map_add, map_mul, map_sub, AlgEquiv.commutes, h.cj_cj]; ring
    have f2 : Algebra.trace K B ((algebraMap K B a + algebraMap K B b * θ) * (cj θ * (θ - cj θ)))
        = (-a) * (t ^ 2 - 4 * n) := by
      apply h.inj
      rw [e2, map_mul (algebraMap K B) (-a), ← h.delta_sq]
      simp only [map_add, map_mul, map_sub, map_neg, AlgEquiv.commutes, h.cj_cj]; ring
    have g1 := hx _ h.int_delta
    have g2 := hx _ ((int_cj cj h.int_gen).mul h.int_delta)
    rw [f1] at g1; rw [f2] at g2
    exact ⟨by simpa using neg_mem (h.mem_of_mul_disc g2), h.mem_of_mul_disc g1⟩
  · intro hx y hy
    apply h.mem_of_int'
    rw [h.trace_eq hr]
    exact (hx.mul hy).add (int_cj cj (hx.mul hy))
