-- Prove2me | solution 1 for GlobalTheory.Cut.ShaBound.conj_mem_Dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:49:05.968432+00:00
-- url     : https://prove2.me/submissions/ff4677f0-fb29-4e0c-9627-66d40133b94b

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.ShaBound
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
namespace GlobalTheory.Cut.ShaBound
theorem _root_.solution {A : ValuationSubring Ω} {g σ : G F Ω} (hσ : σ ∈ Dec (F := F) (g • A)) :
    g⁻¹ * σ * g ∈ Dec (F := F) A := by
  have h : σ • g • A = g • A := hσ
  show (g⁻¹ * σ * g) • A = A
  rw [mul_smul, mul_smul, h, inv_smul_smul]
end GlobalTheory.Cut.ShaBound
