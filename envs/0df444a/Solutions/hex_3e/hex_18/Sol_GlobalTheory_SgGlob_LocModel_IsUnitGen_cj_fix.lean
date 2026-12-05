-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.IsUnitGen.cj_fix
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:32:19.440528+00:00
-- url     : https://prove2.me/submissions/3423d9fe-a2e5-46a0-8abb-2c89950b32c7

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_f0.hex_fb.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_sub_cj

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
theorem solution (x : B) : cj x = x ↔ ∃ a : K, algebraMap K B a = x := by
  constructor
  · intro hx
    obtain ⟨a, b, rfl⟩ := h.gen x
    have e := h.sub_cj a b
    rw [hx, sub_self, zero_mul, ← map_zero (algebraMap K B)] at e
    have hb : b = 0 := (mul_eq_zero.1 (h.inj e).symm).resolve_right h.disc_ne
    exact ⟨a, by simp [hb]⟩
  · rintro ⟨a, rfl⟩; exact cj.commutes a
