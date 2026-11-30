-- Prove2me | solution 1 for GlobalTheory.Ker.DCos.mulVec_mem_latHat
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:43:59.026528+00:00
-- url     : https://prove2.me/submissions/ad6afb58-4284-4e0b-adbf-f03d36e7afb2

import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.DCos
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.DCos
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {k : ℕ}
theorem _root_.solution {L L' : Set (Fin k → E)} {δ : Matrix (Fin k) (Fin k) E}
    (h : ∀ v ∈ L, δ *ᵥ v ∈ L') {u : Fin k → Af F ⊗[F] E} (hu : u ∈ latHat F E L) :
    δ.map (inclR (F := F) (Af F)) *ᵥ u ∈ latHat F E L'  := by
  refine AddSubgroup.closure_induction (p := fun u _ => δ.map (inclR (F := F) (Af F)) *ᵥ u ∈ latHat F E L')
    ?_ ?_ ?_ ?_ hu
  · rintro y ⟨b, hb, x, hx, rfl⟩
    refine AddSubgroup.subset_closure ⟨b, hb, δ *ᵥ x, h x hx, ?_⟩
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ((1 : Af F) ⊗ₜ[F] δ i j) * (b ⊗ₜ[F] x j) = b ⊗ₜ[F] (δ i j * x j)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · rw [Matrix.mulVec_zero]; exact zero_mem _
  · intro u v _ _ hu hv
    rw [Matrix.mulVec_add]; exact add_mem hu hv
  · intro u _ hu
    rw [Matrix.mulVec_neg]; exact neg_mem hu

