-- Prove2me | solution 1 for UpperTheory.V.Lit.Bor.del_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:52:23.6676+00:00
-- url     : https://prove2.me/submissions/ab9e1237-ff71-432d-8f35-a4dd32235a1e

import Mathlib
import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl
import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible
open scoped TensorProduct ComplexOrder
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Bor
variable {E : Type} [Field E] {a : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
  (L : Lie E a →ₗ[ℝ] Module.End ℂ M) {n : ℕ} (e : Fin n → Herm E a)
namespace UpperTheory.V.Lit.Bor
theorem _root_.solution {q : ℕ} (ω : Herm E a [⋀^Fin (q + 1)]→ₗ[ℝ] M) (X : Fin q → Herm E a) :
    del L e ω X = ∑ j, L (toL (e j).1) (ω (Matrix.vecCons (e j) X)) := by
  have h : ∀ (s : Finset (Fin n)) (f : Fin n → Herm E a [⋀^Fin q]→ₗ[ℝ] M), (∑ j ∈ s, f j) X = ∑ j ∈ s, f j X := fun s f => by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons j s hj ih => rw [Finset.sum_cons, Finset.sum_cons, AlternatingMap.add_apply, ih]
  rw [del, h]
  rfl
end UpperTheory.V.Lit.Bor
