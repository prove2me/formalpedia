-- Prove2me | solution 1 for GlobalTheory.Transport.LevelDatum.val_mul_mul_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:21:12.13409+00:00
-- url     : https://prove2.me/submissions/0df73f96-e57c-4622-a9bb-d0c240af5f18

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_6a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CongAt
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_c1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSubLtOfHasRes
import Definitions.hex_39.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletion
import Definitions.hex_38.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PhiTTransport
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Transport GlobalTheory.Transport.LevelDatum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
variable {hc : Formalism.BasicNotions.CMData F E}
variable {a b : ℕ}
variable {ST SG Q SG' Q' : Finset (HeightOneSpectrum (𝓞 E))}
omit [StarRing E]
namespace GlobalTheory.Transport.LevelDatum
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {A : Matrix (Fin b) (Fin b) (AfE F E)} {D : Matrix (Fin b) (Fin a) (AfE F E)}
    {C : Matrix (Fin a) (Fin a) (AfE F E)} (hA : ∀ r s, Valued.v (adAt F P (A r s)) ≤ 1) (hD : ∀ r s, Valued.v (adAt F P (D r s)) < 1)
    (hC : ∀ r s, Valued.v (adAt F P (C r s)) ≤ 1) (r : Fin b) (s : Fin a) : Valued.v (adAt F P ((A * D * C) r s)) < 1 := by
  rw [Matrix.mul_apply, map_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
  rw [map_mul, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right' (hC j s)) ?_
  rw [Matrix.mul_apply, map_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
  rw [map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' (hA r l)) (hD l j)
end GlobalTheory.Transport.LevelDatum
