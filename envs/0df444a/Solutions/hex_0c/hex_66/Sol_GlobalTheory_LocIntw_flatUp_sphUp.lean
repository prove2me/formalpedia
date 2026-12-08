-- Prove2me | solution 1 for GlobalTheory.LocIntw.flatUp_sphUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:19:55.218133+00:00
-- url     : https://prove2.me/submissions/87165fc4-4b92-4e7c-8865-41fa63c613d7

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_LocIntw_hgtUp_pos
import Theorems.hex_18.hex_b7.Thm_GlobalTheory_LocIntw_flatUp_apply
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_f2.hex_70.Thm_GlobalTheory_Doubling_npow_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_LFun_npow_add
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ}
  (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (ν : (R ⊗[F] E)ˣ →* ℝ≥0) (K : Subgroup (HA R σ Q))
variable {R σ Q ν K}
namespace GlobalTheory.LocIntw
theorem _root_.solution (s₀ s : ℂ) : flatUp R σ Q ν K (sphUp R σ Q ν K s₀) s₀ s = sphUp R σ Q ν K s := funext fun g => by
  rw [flatUp_apply, sphUp, sphUp, ← npow_add (hgtUp_pos g)]
  congr 1; ring
end GlobalTheory.LocIntw
