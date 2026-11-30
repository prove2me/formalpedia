-- Prove2me | solution 1 for PositivityTheory.EqVol.levelConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:01:08.561642+00:00
-- url     : https://prove2.me/submissions/2d340b67-39d5-4bce-8444-82763d3e2eee

import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_87.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultilinearSubMem
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
import Definitions.hex_b7.hex_7d.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CongCompactOpen
import Definitions.hex_e8.hex_28.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisBis
import Definitions.hex_20.hex_d0.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_DiagMulVecTmul
import Theorems.hex_e9.hex_fc.Thm_PositivityTheory_EqVol_mulVec_hat_smul
import Theorems.hex_5a.hex_99.Thm_PositivityTheory_EqVol_conj_congGrp
import Theorems.hex_5e.hex_6b.Thm_PositivityTheory_EqVol_conj_mem_su
import Theorems.hex_1a.hex_e2.Thm_PositivityTheory_EqVol_mem_conjBy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
namespace PositivityTheory.EqVol
theorem _root_.solution : LevelConj := by
  intro F E _ _ _ _ _ N c J Λ Λ' 𝔞 g hg h
  have hinv : ∀ x, ((g⁻¹ : GL (Fin N) (Adf F E)) : Matrix (Fin N) (Fin N) (Adf F E)) *ᵥ
      ((g : Matrix (Fin N) (Fin N) (Adf F E)) *ᵥ x) = x := fun x => by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have h2 : ∀ x, x ∈ hatLat F (𝔞 • Λ).toAddSubgroup ↔
      (g : Matrix (Fin N) (Fin N) (Adf F E)) *ᵥ x ∈ hatLat F (𝔞 • Λ').toAddSubgroup := fun x =>
    ⟨mulVec_hat_smul 𝔞 (fun y => (h y).1) x, fun hx => hinv x ▸ mulVec_hat_smul 𝔞 (fun y hy => (h _).2 (by
      rwa [mulVec_mulVec, Units.mul_inv, one_mulVec])) _ hx⟩
  ext k
  rw [mem_conjBy]
  exact and_congr (conj_mem_su hg) (conj_congGrp g h h2 k)
end PositivityTheory.EqVol
