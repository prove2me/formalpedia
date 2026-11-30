-- Prove2me | solution 1 for GlobalTheory.Dec.continuous_leadMinor_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:39:42.492183+00:00
-- url     : https://prove2.me/submissions/75d25106-23bd-49ca-8b96-e9cfa994a0c2

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Theorems.hex_33.hex_fa.Thm_Formalism_REAL_mem_KG
import Theorems.hex_c0.hex_73.Thm_GlobalTheory_Dec_FormF_toMK_cont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Dec.FormF
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec
variable {n : ℕ}
namespace GlobalTheory.Dec
theorem _root_.solution (ε : Fin n → Bool) (l : ℕ) (hl : l ≤ n) :
    Continuous (fun p : KG ε × (Fin n → Fin n → ℂ) =>
      leadMinor ((toMK p.1)⁻¹ * Matrix.of p.2 * toMK p.1) l hl) := by
  have hinv : ∀ k : KG ε, (toMK k)⁻¹ = (toMK k)ᴴ := fun k =>
    Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp ((mem_KG ε _).1 k.2).1)
  simp_rw [hinv]
  unfold leadMinor
  have hc : Continuous (fun k : KG ε => toMK k) := toMK_cont ε
  have hz : Continuous (fun p : KG ε × (Fin n → Fin n → ℂ) => Matrix.of p.2) := continuous_snd
  exact ((((hc.comp continuous_fst).matrix_conjTranspose).matrix_mul hz).matrix_mul
    (hc.comp continuous_fst)).matrix_submatrix _ _ |>.matrix_det
end GlobalTheory.Dec
