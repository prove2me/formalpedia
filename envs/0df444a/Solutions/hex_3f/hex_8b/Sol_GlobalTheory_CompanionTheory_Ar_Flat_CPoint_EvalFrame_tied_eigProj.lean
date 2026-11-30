-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame.tied_eigProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:42:40.200191+00:00
-- url     : https://prove2.me/submissions/d52fbee6-6a2d-4567-b5db-ff7a7b89404c

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_03.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumEmbeddingDualInt
import Definitions.hex_8e.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReduceLatticeCoordsToResidue
import Theorems.hex_25.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_comb_sum
import Theorems.hex_9e.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_comb_inj
import Theorems.hex_5e.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_mem_span_iff
import Theorems.hex_14.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_psi_sum
import Theorems.hex_cb.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_EvalFrame_rho_comb_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame
variable {E : Type} [Field E] [NumberField E] {Ω : Type} [Field Ω] {Vs : Type} [AddCommGroup Vs] [Module Ω Vs]
  {C : Type} [Field C] {R' : Subring Ω} {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame
theorem _root_.solution {ρ : 𝓞 E →+* Module.End Ω Vs} {ρC : 𝓞 E →+* Module.End C (Fin g → C)} {σ : E →+* Ω}
    {σC : E →+* C} {ℓ : Fin g → Vs} {ψ : R' →+* C} (hl : LinearIndependent Ω ℓ)
    (hst : ∀ a i, ρ a (ℓ i) ∈ Submodule.span R' (Set.range ℓ)) (ht : Tied ℓ ψ ρ ρC)
    (hσ : ∀ e : E, ∃ h : σ e ∈ R', ψ ⟨σ e, h⟩ = σC e) {x y : Fin g → R'}
    (h : HT.eigProj ρ σ (comb ℓ x) = comb ℓ y) :
    HT.eigProj ρC σC (fun i => ψ (x i)) = fun i => ψ (y i) := by
  have h1 : ∀ k, ∃ x' : Fin g → R', comb ℓ x' = ρ (RingOfIntegers.basis E k) (comb ℓ x) :=
    fun k => mem_span_iff.mp (rho_comb_mem hst _ x)
  choose x' hx' using h1
  have hy : y = ∑ k, (⟨σ (HT.dualInt E k), (hσ _).choose⟩ : R') • x' k := by
    apply comb_inj hl
    rw [← h, comb_sum]
    unfold HT.eigProj
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx']
    rfl
  have ht' := fun k => ht (RingOfIntegers.basis E k) x (x' k) (hx' k).symm
  rw [hy, psi_sum]
  unfold HT.eigProj
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hσ (HT.dualInt E k)).choose_spec, ← ht' k]
  rfl
end GlobalTheory.CompanionTheory.Ar.Flat.CPoint.EvalFrame
