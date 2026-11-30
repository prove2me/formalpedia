-- Prove2me | solution 1 for GlobalTheory.Cut.ShaBound.LocTriv.mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:28:20.910198+00:00
-- url     : https://prove2.me/submissions/90d19239-47ba-4299-8090-d5c07ff2c737

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Theorems.hex_e3.hex_17.Thm_GlobalTheory_Cut_ShaBound_LocTriv_vanish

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
variable [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime] (Dd : LData F Ω l) (e : ℤ) (A : Places F Ω)
variable {Dd e A}
namespace GlobalTheory.Cut.ShaBound
namespace LocTriv
theorem _root_.solution {f : G F Ω → QZ l} (hf : LocTriv Dd e A f) : f ∈ LinearMap.range (infl Dd e) := by
  let f' : GS Ω (Dd.S : Set (HeightOneSpectrum (𝓞 F))) → QZ l := Quotient.lift f fun a b hab => by
    have h1 := hf.vanish _ (QuotientGroup.leftRel_apply.1 hab)
    have h2 := hf.1.2 a (a⁻¹ * b)
    rw [mul_inv_cancel_left, h1, map_zero, add_zero] at h2
    exact h2.symm
  refine ⟨⟨f', hf.1.1.quotient_lift _, fun a b => ?_⟩, rfl⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  exact hf.1.2 a b
end LocTriv
end GlobalTheory.Cut.ShaBound
