-- Prove2me | Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromKSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromKSurjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:23:20.26714+00:00
-- url     : https://prove2.me/theorems/a2559b11-cc9e-49c0-8bf2-aae2b1604c7c
-- title:
--   From KSurjective
-- statement:
--   Definitions and structural lemmas for From KSurjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromKSurjective.lean

import Mathlib
import Definitions.hex_de.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemShaKernelIffLocallyTrivial
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace GlobalTheory.LKTorus.KerOne
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] [Algebra K L]
def cK (c : L →ₐ[ℚ] L) (hcK : ∀ x : K, c (algebraMap K L x) = algebraMap K L x) : L →ₐ[K] L :=
  { c.toRingHom with commutes' := hcK }
@[simp] theorem cK_apply (c : L →ₐ[ℚ] L) (hcK : ∀ x : K, c (algebraMap K L x) = algebraMap K L x) (x : L) :
    cK c hcK x = c x := rfl
def fixOfK (c : L →ₐ[ℚ] L) (hcK : ∀ x : K, c (algebraMap K L x) = algebraMap K L x) : Kˣ →* fixU ℚ c where
  toFun a := ⟨Units.map (algebraMap K L : K →* L) a, hcK a⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
def fromK (c : L →ₐ[ℚ] L) (hcK : ∀ x : K, c (algebraMap K L x) = algebraMap K L x) : Kˣ →* H1 ℚ c :=
  (QuotientGroup.mk' (normSub ℚ c)).comp (fixOfK c hcK)
variable (K L) in

def ratNormSub : Subgroup Kˣ :=
  (Units.map (algebraMap ℚ K : ℚ →* K)).range ⊔ GlobalTheory.QuadSymbol.globalNorms K L
section Quad
variable [Algebra.IsQuadraticExtension K L]
def cE (c : L →ₐ[ℚ] L) (hcK : ∀ x : K, c (algebraMap K L x) = algebraMap K L x) : L ≃ₐ[K] L :=
  AlgEquiv.ofBijective (cK c hcK) (Algebra.IsAlgebraic.algHom_bijective _)
end Quad
end GlobalTheory.LKTorus.KerOne


