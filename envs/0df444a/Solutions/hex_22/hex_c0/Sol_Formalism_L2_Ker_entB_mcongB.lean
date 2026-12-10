-- Prove2me | solution 1 for Formalism.L2.Ker.entB_mcongB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T01:00:08.644083+00:00
-- url     : https://prove2.me/submissions/7517e596-b144-40fa-af7d-d5184795777e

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
import Theorems.hex_aa.hex_09.Thm_Formalism_L2_Ker_mcong_of
import Theorems.hex_f2.hex_13.Thm_Formalism_L2_Ker_entB_inB
import Theorems.hex_d4.hex_ca.Thm_Formalism_L2_Ker_entB_outB
import Theorems.hex_ce.hex_7d.Thm_Formalism_L2_Ker_entB_addB
import Theorems.hex_47.hex_99.Thm_Formalism_L2_Ker_intAt_zeroB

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
namespace Formalism.L2.Ker
theorem _root_.solution {q : ℕ} (hq0 : q ≠ 0) (hq : (q : 𝓞 E) ∈ P.asIdeal) (k₀ n' n : ℕ) (ex' ex : ℕ → ℕ) (x z : HomE E (n' + 0) (n + 0))
    (hz : ∀ s l, IntAt P ((q : E)⁻¹ * z (Pi.single s 1) l)) :
    MCong P q (LocE.entB q k₀ 0 n' 0 n ex' ex x) (LocE.entB q k₀ 0 n' 0 n ex' ex (x + z)) := by
  rw [entB_addB]
  refine mcong_of hq0 hq fun p p' => ?_
  by_cases h : p < n + 0 ∧ p' < n' + 0
  · rw [entB_inB _ _ _ _ _ _ _ h.1 h.2, div_eq_inv_mul]
    exact hz _ _
  · rw [entB_outB _ _ _ _ _ _ _ h, zero_div]
    exact intAt_zeroB
end Formalism.L2.Ker
