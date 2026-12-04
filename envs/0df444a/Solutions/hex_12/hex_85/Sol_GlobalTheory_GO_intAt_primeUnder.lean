-- Prove2me | solution 1 for GlobalTheory.GO.intAt_primeUnder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:07:00.135049+00:00
-- url     : https://prove2.me/submissions/21b77cf2-dbfc-4c0b-ad31-4ba7f05cd804

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLiftStatement
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbeddingStatement
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusDecompositionUnramifiedPrimeStatement
import Definitions.hex_bd.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusNontrivialOnInertQuadraticStatement
import Definitions.hex_55.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CosetDecompositionEvenOrderStatement
import Definitions.hex_69.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisIndexTwoCmConjugationStatement
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Theorems.hex_cb.hex_19.Thm_GlobalTheory_GO_mem_primeUnder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO
namespace GlobalTheory.GO
theorem _root_.solution {E : Type} [Field E] [NumberField E] (g : E ≃ₐ[ℚ] E) (Q : HeightOneSpectrum (𝓞 E)) (x : E) :
    IntAt (primeUnder g Q) x ↔ IntAt Q (g x) := by
  constructor
  · rintro ⟨r, s, hs, h⟩
    refine ⟨g • r, g • s, hs, ?_⟩
    have := congrArg g h
    rw [map_mul] at this
    exact this
  · rintro ⟨r, s, hs, h⟩
    refine ⟨g⁻¹ • r, g⁻¹ • s, by rwa [mem_primeUnder, smul_inv_smul], ?_⟩
    have := congrArg g.symm h
    rw [map_mul, AlgEquiv.symm_apply_apply] at this
    exact this
end GlobalTheory.GO
