-- Prove2me | solution 1 for Formalism.L2.Ker.lamGvS_congrB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:46:31.983309+00:00
-- url     : https://prove2.me/submissions/884de12d-a1fd-42f6-8c2c-6e2af4f12007

import Mathlib
import Definitions.hex_c1.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_MatrixKernelDiamondCommutation
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Theorems.hex_2d.hex_cf.Thm_Formalism_L2_Ker_intAt_sumB
import Theorems.hex_cc.hex_76.Thm_Formalism_L2_Ker_reduction_sum_eq_sum_reduction
import Theorems.hex_c1.hex_bc.Thm_Formalism_L2_Ker_det_congrB
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
namespace Formalism.L2.Ker
theorem _root_.solution {q : ℕ} {M M' : ℕ → ℕ → E} (h : MCong P q M M') (hI : ∀ p p', IntAt P (M p p')) (k₀ r t j : ℕ) :
    LocE.lamGvS ψ₀ χ k₀ r t j M' = LocE.lamGvS ψ₀ χ k₀ r t j M := by
  have hI' : ∀ p p', IntAt P (M' p p') := fun p p' => (h.int p p').2 (hI p p')
  unfold LocE.lamGvS
  have e1 : redP P (∑ i ∈ Finset.range (k₀ - 1), M' i (i + 1) + ∑ i ∈ Finset.range (r - k₀ - 1), M' (k₀ + i) (k₀ + i + 1)) =
      redP P (∑ i ∈ Finset.range (k₀ - 1), M i (i + 1) + ∑ i ∈ Finset.range (r - k₀ - 1), M (k₀ + i) (k₀ + i + 1)) := by
    rw [reduction_add (intAt_sumB P _ _ fun i => hI' _ _) (intAt_sumB P _ _ fun i => hI' _ _),
      reduction_add (intAt_sumB P _ _ fun i => hI _ _) (intAt_sumB P _ _ fun i => hI _ _),
      reduction_sum_eq_sum_reduction P _ _ fun i => hI' _ _, reduction_sum_eq_sum_reduction P _ _ fun i => hI' _ _, reduction_sum_eq_sum_reduction P _ _ fun i => hI _ _, reduction_sum_eq_sum_reduction P _ _ fun i => hI _ _]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => h.red _ _
    · exact Finset.sum_congr rfl fun i _ => h.red _ _
  rw [e1]
  congr 1
  exact Finset.prod_congr rfl fun i _ => det_congrB h hI (χ i) t (fun s => r + i * t + s.1) (fun s => r + i * t + s.1)
end Formalism.L2.Ker
