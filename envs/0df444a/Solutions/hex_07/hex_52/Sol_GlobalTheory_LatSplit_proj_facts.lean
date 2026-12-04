-- Prove2me | solution 1 for GlobalTheory.LatSplit.proj_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:31:58.140968+00:00
-- url     : https://prove2.me/submissions/4a355bd7-3359-4ecb-8c2d-21a37ff3f17b

import Mathlib
import Definitions.hex_31.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RowsExhaust
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Definitions.hex_31.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeneralizedEigenPartProjectorMemHeckeAlgebraStatement
import Definitions.hex_eb.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFormLatticeEqSumLocalisedLattices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef NumberField IsDedekindDomain GlobalTheory.EtaJoin
noncomputable section
open GlobalTheory GlobalTheory.LatSplit
variable {D : D7} {M : MtFam D}
namespace GlobalTheory.LatSplit
theorem _root_.solution {K V : Type} [Field K] [AddCommGroup V] [Module K V] {P Q : Submodule K V} (hc : IsCompl P Q)
    (t : Module.End K V) (hP : ∀ x ∈ P, t x = x) (hQ : ∀ x ∈ Q, t x = 0) (y : V) : t y ∈ P ∧ y - t y ∈ Q := by
  have hy : y ∈ P ⊔ Q := hc.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add, hP p hp, hQ q hq, add_zero, add_sub_cancel_left]
  exact ⟨hp, hq⟩
end GlobalTheory.LatSplit
