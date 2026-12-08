-- Prove2me | solution 1 for P2M_Formalism_L2_Col_recDGamAll_prime_le__3f8648a98b92
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:35:47.603483+00:00
-- url     : https://prove2.me/submissions/357dafc8-5328-44ba-9e2f-6b41ee031b91

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Theorems.hex_da.hex_17.Thm_Formalism_L2_Col_recDGamAll_dvd_minkM
import Theorems.hex_5c.hex_66.Thm_Formalism_L2_Col_recDGamAll_prime_le
import Theorems.hex_09.hex_db.Thm_Formalism_L2_Col_twMink_holds
import Theorems.hex_22.hex_94.Thm_Formalism_BasicNotions_prime_le_of_dvd_minkM
import Theorems.hex_d6.hex_3f.Thm_Formalism_L2_Col_dGamAut_dvd_minkM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {σ₀ : X.K →+* ℂ}
namespace Formalism.L2.Col
theorem _root_.solution {Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs} (hX : X.Ok) (G : ChainGlob W σ₀) {p : ℕ} (hp : p.Prime)
    (h : p ∣ recDGamAll W Λ hX G) : p ≤ 2 * X.f * R.N R.m + 1 := by
  first
  | exact recDGamAll_prime_le hX G (twMink_holds hX G) hp h
  | exact recDGamAll_prime_le (Λ := Λ) hX G (twMink_holds hX G) hp h
  | exact prime_le_of_dvd_minkM hp (h.trans (recDGamAll_dvd_minkM hX G (twMink_holds hX G)))
  | (rw [recDGamAll_eq hX G] at h; exact prime_le_of_dvd_minkM hp (h.trans (dGamAut_dvd_minkM hX)))
end Formalism.L2.Col
