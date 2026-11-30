-- Prove2me | solution 1 for GlobalTheory.InertHyperbolic.exists_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:00:10.073443+00:00
-- url     : https://prove2.me/submissions/f44d1855-f168-4eae-89e4-89798ecef320

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMatrixStandardToHyperbolicInertPlace
import Theorems.hex_75.hex_7e.Thm_GlobalTheory_InertHyperbolic_maxId_prime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.InertHyperbolic
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.InertHyperbolic
theorem _root_.solution (V : VF C) :
    ∃ (K : Type) (_ : Field K) (φ : V.RR →+* K), ∀ x, φ x = 0 ↔ V.MM (x : C) := by
  haveI := maxId_prime V
  refine ⟨FractionRing (V.RR ⧸ maxId V), inferInstance,
    (algebraMap (V.RR ⧸ maxId V) _).comp (Ideal.Quotient.mk _), fun x => ?_⟩
  rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  rfl
end GlobalTheory.InertHyperbolic
