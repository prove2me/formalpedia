-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Levi.Fr.iG_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:38:35.319016+00:00
-- url     : https://prove2.me/submissions/4d61e1f2-655b-45e7-8b0c-7c6865eb0822

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_89.hex_02.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_iM_map
import Theorems.hex_02.hex_27.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_iG_val
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_7b.hex_53.Thm_PositivityTheory_ThKEst_Sieg_yx_eq_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' yx_eq_one)
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin m) (Fin m) E} {P : Matrix (Fin n) (Fin m) E}
  {Q : Matrix (Fin m) (Fin n) E} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
namespace GlobalTheory.CompanionTheory.RedCov.Levi
namespace Fr
theorem _root_.solution (hσ : IsCMExt F E σ) (h₀ : Fr (σ : E →+* E) J J' P Q (hd X) (hd Y)) {γ : GAd σ J'}
    (hγ : γ ∈ ratPts σ J') : (h₀.ad hσ).iG γ ∈ ratPts σ J := by
  obtain ⟨γ₀, hγ₀, e⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hγ)
  refine Subgroup.mem_subgroupOf.2 (Subgroup.mem_map.2 ⟨(h₀.iU ⟨γ₀, hγ₀⟩).1, (h₀.iU ⟨γ₀, hγ₀⟩).2, Units.ext ?_⟩)
  have e1 : (matHom _ σ J' γ).1 = γ₀.1.map (inclR (F := F) (AF F)) := (congrArg Units.val e).symm
  change (iM P Q γ₀.1).map (inclR (F := F) (AF F)) = (matHom _ σ J ((h₀.ad hσ).iG γ)).1
  rw [Fr.iG_val, e1, iM_map]
end Fr
end GlobalTheory.CompanionTheory.RedCov.Levi
