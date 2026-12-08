-- Prove2me | solution 1 for GlobalTheory.FockTransl.monoSpan_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:12:42.907423+00:00
-- url     : https://prove2.me/submissions/9d61ba88-307c-4271-8c8b-d2033bcbec64

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_ad.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableConjMonomialBargmannGaussianStatement
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralBargmannEqZeroOfMoments
import Theorems.hex_13.hex_d5.Thm_GlobalTheory_FockTransl_conjMono_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransl
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.FockTransl
theorem _root_.solution {P Q : VCx ι a b → ℂ} (hP : P ∈ monoSpan ι a b) (hQ : Q ∈ monoSpan ι a b) :
    P * Q ∈ monoSpan ι a b := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨m', rfl⟩, rfl⟩
  exact ⟨m + m', funext fun z => conjMono_add m m' z⟩
end GlobalTheory.FockTransl
