-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TilX.hasRes_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:05:08.161796+00:00
-- url     : https://prove2.me/submissions/5dc6b1bf-6a55-48af-ba5c-aec925e69bcb

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_Mem_Col2_valued_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TilX
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
namespace GlobalTheory.Mem.Col2.TilX
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (P : HeightOneSpectrum (𝓞 E)) (a b : ι → P.adicCompletion E) (i : ι) (c : 𝓞 E ⧸ P.asIdeal) (r : 𝓞 E)
    (hi : HasRes P (a i) c) (ha : ∀ j, j ≠ i → HasRes P (a j) 0) (hb : ∀ j, Valued.v (b j) ≤ 1)
    (hbi : b i = algebraMap E _ (algebraMap (𝓞 E) E r)) :
    HasRes P (∑ j, a j * b j) (c * Ideal.Quotient.mk P.asIdeal r) := by
  obtain ⟨r0, rfl, h0⟩ := hi
  refine ⟨r0 * r, map_mul _ _ _, ?_⟩
  have e : ∑ j, a j * b j - algebraMap E _ (algebraMap (𝓞 E) E (r0 * r)) =
      ∑ j ∈ Finset.univ.erase i, a j * b j + (a i - algebraMap E _ (algebraMap (𝓞 E) E r0)) * b i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hbi, map_mul, map_mul]
    ring
  rw [e]
  refine Valuation.map_add_lt _ (Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_) ?_
  · obtain ⟨s, hs, h1⟩ := ha j (Finset.ne_of_mem_erase hj)
    have h2 : Valued.v (algebraMap E (P.adicCompletion E) (algebraMap (𝓞 E) E s)) < 1 := by
      rw [valued_algebraMap, HeightOneSpectrum.valuation_lt_one_iff_mem]
      exact Ideal.Quotient.eq_zero_iff_mem.1 hs
    have h3 := Valuation.map_add_lt _ h1 h2
    rw [sub_add_cancel] at h3
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hb j)) h3
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hb i)) h0
end GlobalTheory.Mem.Col2.TilX
