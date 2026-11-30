-- Prove2me | solution 1 for GlobalTheory.BlockComplement.hasTrace_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:53:31.760662+00:00
-- url     : https://prove2.me/submissions/c40fb45f-7afe-4c12-92ea-111f7a6dcfb7

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Theorems.hex_50.hex_fa.Thm_GlobalTheory_BlockComplement_map_trace_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockComplement
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
variable (D : D7)
variable {D}
namespace GlobalTheory.BlockComplement
theorem _root_.solution (hG : GaloisRepsCusp D) (i : D.nd.Loc) {a : ℕ} (ha : 1 ≤ a) (π : D.naut.CG a)
    (hc : D.naut.csd π) (hr : D.naut.ralg π) : HasTrace D.naut i fun w =>
      sumEig D.naut π w * ((normV w : ℕ) : ℂ) ^ ((((1 - (a : ℝ)) / 2 : ℝ)) : ℂ) := by
  obtain ⟨r, h1, -, h3⟩ := hG i a ha π hc hr
  refine ⟨fun g => ((r g : GL (Fin a) _) : Matrix (Fin a) (Fin a) _).trace,
    ⟨Fin a, inferInstance, inferInstance, (Units.coeHom _).comp r, fun _ => rfl⟩, h1.matrix_trace, ?_⟩
  filter_upwards [h3, D.naut.locG_unr_ae π] with w h4 h5 _ B σ hB hσ
  refine (map_trace_eq_sum _ _ _ (h4 B σ hB hσ)).trans ?_
  rw [D.naut.frobEig_tw _ _ h5, Multiset.sum_map_mul_right, Multiset.map_id']
  rfl
end GlobalTheory.BlockComplement
