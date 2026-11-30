-- Prove2me | solution 1 for GlobalTheory.Cut.ShaBound.exists_toSha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:30:53.355062+00:00
-- url     : https://prove2.me/submissions/2f39c537-fa44-4c41-867a-0e0a4d4de43c

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Theorems.hex_b9.hex_c4.Thm_GlobalTheory_Cut_ShaBound_infl_inj
import Theorems.hex_02.hex_ac.Thm_GlobalTheory_Cut_ShaBound_LocTriv_mem_range
import Theorems.hex_3f.hex_9e.Thm_GlobalTheory_Cut_ShaBound_mk_mem_Sha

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
theorem _root_.solution {C : Type} [AddCommGroup C] [Module ℤ_[l] C] (a : C →ₗ[ℤ_[l]] (G F Ω → QZ l))
    (ha : ∀ x, LocTriv Dd e A (a x)) :
    ∃ Ψ : C →ₗ[ℤ_[l]] ↥(Sha Dd e), ∀ x, Ψ x = 0 → ∃ m, ∀ g, a x g = twG Dd e g m - m := by
  let a' := LinearMap.codRestrictOfInjective a (infl Dd e) infl_inj fun x => (ha x).mem_range
  have h : ∀ x, infl Dd e (a' x) = a x := fun x => LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x
  refine ⟨LinearMap.codRestrict _ ((Submodule.mkQ _).comp a') fun x => mk_mem_Sha (A := A) _ (by rw [h]; exact ha x),
    fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := (mem_coboundaries1 _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val hx))
  refine ⟨m, fun g => ?_⟩
  rw [← h]
  exact hm _
end GlobalTheory.Cut.ShaBound
