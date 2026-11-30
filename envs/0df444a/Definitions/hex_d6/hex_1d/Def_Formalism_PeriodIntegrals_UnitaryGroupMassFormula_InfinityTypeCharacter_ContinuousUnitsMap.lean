-- Prove2me | Definitions.hex_d6.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ContinuousUnitsMap
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ContinuousUnitsMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T23:13:04.456727+00:00
-- url     : https://prove2.me/theorems/d61d8a8b-316c-4f0a-a1ac-e7fdf4046013
-- title:
--   Continuous Units Map
-- statement:
--   Definitions and structural lemmas for Continuous Units Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfinityTypeCharacter/ContinuousUnitsMap.lean

import Mathlib
import Definitions.hex_c5.hex_ac.Def_Formalism_PeriodIntegrals_InfTypeChar
import Definitions.hex_e0.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ExtensionEmbeddingAlgebraMap
import Theorems.hex_bd.hex_f2.Thm_PI_InfTypeCharW_exists_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
namespace PI.InfTypeCharW
variable {L : Type} [Field L] [NumberField L]
def projAt (w : InfinitePlace L) : AdeleRing (𝓞 L) L →+* w.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace L => w.Completion) w).comp
    (RingHom.fst (InfiniteAdeleRing L) (FiniteAdeleRing (𝓞 L) L))
def compAt (w : InfinitePlace L) : Ideles L →* (w.Completion)ˣ := Units.map (projAt w).toMonoidHom
def ext (φ : L →+* ℂ) : (InfinitePlace.mk φ).Completion →+* ℂ := (exists_ext φ).choose
def chi (φ : L →+* ℂ) : Ideles L →* ℂˣ :=
  normalize.comp ((Units.map (ext φ).toMonoidHom).comp (compAt (InfinitePlace.mk φ)))
def Phi {I : Type} [Fintype I] (φ : I → L →+* ℂ) (n : I → ℤ) : Ideles L →* ℂˣ where
  toFun x := ∏ i, chi (φ i) x ^ n i
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, mul_zpow, Finset.prod_mul_distrib]
end PI.InfTypeCharW


