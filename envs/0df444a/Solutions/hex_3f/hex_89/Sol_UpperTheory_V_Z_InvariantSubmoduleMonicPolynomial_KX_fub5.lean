-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.fub5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:38:02.248157+00:00
-- url     : https://prove2.me/submissions/af04f384-3cdb-4bb0-9f6e-d469076f470d

import Mathlib
import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
theorem _root_.solution {A B T K N : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace T] [MeasurableSpace K] [MeasurableSpace N]
    (a : Measure A) (b : Measure B) (c : Measure T) (d : Measure K) (e : Measure N) [SFinite a] [SFinite b] [SFinite c] [SFinite d]
    [SFinite e] (Ψ : A × B × T × K × N → ℂ) (h : Integrable Ψ (a.prod (b.prod (c.prod (d.prod e))))) :
    ∫ p, Ψ p ∂a.prod (b.prod (c.prod (d.prod e))) = ∫ t, ∫ k, ∫ m : A × B, ∫ x, Ψ (m.1, m.2, t, k, x) ∂e ∂a.prod b ∂d ∂c := by
  have m1 := measurePreserving_prodAssoc (a.prod b) (c.prod d) e
  have m2 : MeasurePreserving ((MeasurableEquiv.refl (A × B)).prodCongr (MeasurableEquiv.prodAssoc (α := T) (β := K) (γ := N)))
      ((a.prod b).prod ((c.prod d).prod e)) ((a.prod b).prod (c.prod (d.prod e))) :=
    (MeasurePreserving.id _).prod (measurePreserving_prodAssoc c d e)
  have m3 := measurePreserving_prodAssoc a b (c.prod (d.prod e))
  have m := (m1.trans m2).trans m3
  have h1 := (m.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 h
  rw [← m.integral_comp', show (fun x => Ψ _) = Ψ ∘ _ from rfl, integral_prod _ h1, integral_prod_symm _ h1.integral_prod_left,
    integral_prod _ h1.integral_prod_left.integral_prod_right]
  rfl
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
