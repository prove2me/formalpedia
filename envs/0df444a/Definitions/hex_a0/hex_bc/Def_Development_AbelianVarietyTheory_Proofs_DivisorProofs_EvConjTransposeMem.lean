-- Prove2me | Definitions.hex_a0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvConjTransposeMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T21:32:58.846941+00:00
-- url     : https://prove2.me/theorems/a0bc649e-8b32-51a9-9743-5ba44d470054
-- title:
--   Ev Conj Transpose Mem
-- statement:
--   Definitions and structural lemmas for Ev Conj Transpose Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvConjTransposeMem.lean

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Matrix
open Formalism.REAL (UJ KG toM toMK muK)
open GlobalTheory.PsCo.Pc1 (Mat Poly ev)
open scoped ComplexConjugate InnerProductSpace
namespace GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
lemma continuous_toMK : Continuous (fun k : KG ε => toMK k) :=
  Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
def Gen : Set (Mat n → KG ε → ℂ) :=
  {Φ | ∃ (Q : Poly n) (g : KG ε → ℂ), Continuous g ∧ Φ = fun k h => ev k Q * g h}
lemma coord_mem (a b : Fin n) : Continuous (fun h : KG ε => toMK h a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp continuous_toMK)
end GlobalTheory.PsCo.PcEF.CoefPolyPf
namespace GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
def coordC (ab : Fin n × Fin n) : C(KG ε, ℂ) := ⟨fun h => toMK h ab.1 ab.2, coord_mem ab.1 ab.2⟩
def polyAlg (ε : Fin n → Bool) : StarSubalgebra ℂ C(KG ε, ℂ) := StarAlgebra.adjoin ℂ (Set.range coordC)
end GlobalTheory.PsCo.PcEF.CoefPolyPf
namespace GlobalTheory.PsCo.PcEF.CoefPolyPf
variable {n : ℕ} {ε : Fin n → Bool}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
def avgSpan (ε : Fin n → Bool) (T : Mat n → (W →L[ℂ] W)) (v : W) : Submodule ℂ W :=
  Submodule.span ℂ (Set.range fun P : Poly n => ∫ h, ev (toMK h) P • T (toMK h) v ∂(muK ε))
end GlobalTheory.PsCo.PcEF.CoefPolyPf
namespace GlobalTheory.PsCo.PcEF
end GlobalTheory.PsCo.PcEF


