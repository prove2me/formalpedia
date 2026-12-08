-- Prove2me | solution 1 for GlobalTheory.LocIntw.hgtUp_ad_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:42:20.905703+00:00
-- url     : https://prove2.me/submissions/976400f9-1509-45f1-87f3-f69676684c54

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_c4.hex_43.Thm_GlobalTheory_LocIntw_hgtUp_mul
import Theorems.hex_77.hex_27.Thm_GlobalTheory_LocIntw_mem_KUpAd
import Theorems.hex_c2.hex_2d.Thm_GlobalTheory_LocIntw_aUp_projUp
import Theorems.hex_73.hex_b2.Thm_GlobalTheory_LocIntw_aUp_projArchUp
import Theorems.hex_2c.hex_6a.Thm_GlobalTheory_LocIntw_isIwasawaUp_fin_of
import Theorems.hex_fc.hex_a6.Thm_GlobalTheory_LocIntw_isIwasawaUp_arch_of
import Theorems.hex_05.hex_a6.Thm_GlobalTheory_LocIntw_isIwasawaUp_ad_of
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (Q : Matrix (Fin (n + n)) (Fin (n + n)) E)
variable {σ Q}
variable (hc : IsCMExt F E σ) (hI : ∀ g : GAd σ Q, ∃ p : upperParabolic (AF F) σ Q, ∃ k ∈ KUpAd σ Q, g = p * k)
include hc hI
namespace GlobalTheory.LocIntw
theorem _root_.solution (g : GAd σ Q) : hgtUp _ σ Q (absE F E) (KUpAd σ Q) g =
    (∏ w, hgtUp _ σ Q (absEw F E w) (KUpArch σ Q w) (projArch σ Q w g)) *
      ∏ᶠ v, hgtUp _ σ Q (absEv F E v) (KUpFin σ Q v) (proj σ Q v g) := by
  obtain ⟨p, k, hk, rfl⟩ := hI g
  rw [hgtUp_mul (isIwasawaUp_ad_of hc hI) p hk, absE_apply]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => by
      rw [map_mul, ← coe_projArchUp, hgtUp_mul (isIwasawaUp_arch_of hc hI w) _ ((mem_KUpAd.1 hk).2 w), aUp_projArchUp]
  · exact finprod_congr fun v => by
      rw [map_mul, ← coe_projUp, hgtUp_mul (isIwasawaUp_fin_of hI v) _ ((mem_KUpAd.1 hk).1 v), aUp_projUp]
end GlobalTheory.LocIntw
