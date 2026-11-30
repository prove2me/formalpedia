-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.d_tprod_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:24:49.151055+00:00
-- url     : https://prove2.me/submissions/7af16eab-6449-4be7-ae11-c6f4537baba2

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_ea.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_d_Dstar_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 δ : ℝ} (hH : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0)
    (h6 : VanishingOnXAndXPlus.adm6 D large₂ C' Cl Cg cb Cu cT CT C0 δ) (hδ : 0 ≤ δ) (w : D.what₂.Word) :
    (∏ τ, tvPr D τ w ^ D.R.k)⁻¹ ≤ (1 + δ) * rDD D w := by
  have h := abs_le.1 (h6 hH w)
  have hD := d_Dstar_pos D
  obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := hH.2.1
  have hd : 0 < (D.duS w : ℝ) := by
    refine lt_of_lt_of_le ?_ (h10 w).1
    have hg : 0 < (D.mem w).A.GamP := lt_trans one_pos (D.mem w).A.one_lt_gammaP
    have hC0 : 0 < C0 := lt_of_lt_of_le one_pos hH.2.2
    positivity
  set P : ℝ := ∏ τ, (Tcrit D w τ / Tr D w) ^ D.R.k with hP
  have e : ∏ τ, tvPr D τ w ^ D.R.k = P := rfl
  rw [e]
  have h1 : D.what₂.Dstar / (D.duS w : ℝ) ≤ (1 + δ) * P := by linarith [h.2]
  have hq : 0 < D.what₂.Dstar / (D.duS w : ℝ) := div_pos hD hd
  have hP0 : 0 < P := by
    by_contra hn
    have : (1 + δ) * P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 hn)
    linarith
  unfold rDD
  rw [inv_le_iff_one_le_mul₀ hP0]
  have h2 : 1 ≤ (1 + δ) * P * ((D.duS w : ℝ) / D.what₂.Dstar) := by
    have := mul_le_mul_of_nonneg_right h1 (div_pos hd hD).le
    rwa [div_mul_div_comm, mul_comm D.what₂.Dstar, div_self (by positivity)] at this
  linarith
end Formalism.MainNotions.BridgeLemma
