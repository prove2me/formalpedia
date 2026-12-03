-- Prove2me | solution 1 for GlobalTheory.T.etaleSpaceCohomology_coprod_schemes_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T00:30:19.876332+00:00
-- url     : https://prove2.me/submissions/3259f8e5-e17c-4d62-9c9e-9d132f92027c

import Mathlib
import Definitions.hex_aa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyCoprodSchemesBijective
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyCoprodSchemesBijectiveStatement
import Theorems.hex_4a.hex_79.Thm_GlobalTheory_coh_coprod_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (U : Scheme.{0}) (ι : Type) (V : ι → Scheme.{0}) (j : ∀ i, V i ⟶ U), IsColimit (Cofan.mk U j) → ∀ n : ℤ, Function.Bijective (fun (x : H R (sch.obj U) F n) (i : ι) => pull R (sch.map (j i)) F n x) := by
  first | (exact @GlobalTheory.coh_coprod_bijective) | (exact GlobalTheory.coh_coprod_bijective) | (intros; apply GlobalTheory.coh_coprod_bijective  <;> assumption)
end _root_.GlobalTheory.T
