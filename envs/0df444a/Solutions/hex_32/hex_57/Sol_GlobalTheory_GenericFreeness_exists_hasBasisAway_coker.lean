-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.exists_hasBasisAway_coker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:43:38.263863+00:00
-- url     : https://prove2.me/submissions/6469dbb5-2b9f-4dd0-83c4-e15dbd7d6220

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_fa.hex_73.Thm_GlobalTheory_GenericFreeness_HasBasisAway_quotient
import Theorems.hex_58.hex_c3.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_quotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
universe v
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {R}
namespace GlobalTheory.GenericFreeness
theorem _root_.solution {A₀ : Type*} [CommRing A₀] [Algebra R A₀]
    [Algebra.FiniteType R A₀] {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (φ : A₀ →ₐ[R] A) :
    ∃ a : R, a ≠ 0 ∧
      HasBasisAway a (⊥ : Submodule R (A ⧸ LinearMap.range φ.toLinearMap)) ⊤ := by
  letI : Algebra A₀ A := φ.toRingHom.toAlgebra
  haveI : IsScalarTower R A₀ A := .of_algebraMap_eq fun r => (φ.commutes r).symm
  haveI : Algebra.FiniteType A₀ A := .of_restrictScalars_finiteType R A₀ A
  obtain ⟨a, ha0, ha⟩ := exists_hasBasisAway_quotient R A₀ A (span A₀ {(1 : A)})
    (fg_span_singleton _)
  have e : (span A₀ {(1 : A)}).restrictScalars R = LinearMap.range φ.toLinearMap := by
    ext x
    simp only [restrictScalars_mem, mem_span_singleton, Algebra.smul_def, mul_one]
    rfl
  rw [e] at ha
  exact ⟨a, ha0, ha.quotient⟩
end GlobalTheory.GenericFreeness
