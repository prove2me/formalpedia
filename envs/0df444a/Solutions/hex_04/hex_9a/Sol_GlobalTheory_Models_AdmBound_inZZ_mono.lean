-- Prove2me | solution 1 for GlobalTheory.Models.AdmBound.inZZ_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:53:25.639636+00:00
-- url     : https://prove2.me/submissions/76d6a365-01b2-4792-a5c1-52d6e1d56d54

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_09.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPhiGammaModelExtensionCocyclePairStatement
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelObjAndAbcStatement
import Definitions.hex_ed.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPhiGammaModelSenWeightCountStatement
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLargestModelStatement
import Definitions.hex_f7.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulAddStatement
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCoboundariesOfHerrPairCoboundaryStatement
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesIndependentModCoboundariesLeStatement
import Definitions.hex_f6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapAevalNab
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleCocyclesCardLeSumDims
import Theorems.hex_3b.hex_fd.Thm_GlobalTheory_PhiGam_pull_le_pull
import Theorems.hex_d7.hex_ff.Thm_GlobalTheory_PhiGam_sh_le_sh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.AdmBound
namespace GlobalTheory.Models.AdmBound
theorem _root_.solution {k : Type} [Field k] {l n m r : ℕ} {R : RingPG k l} (D : ModPG R n (Vc k m)) (Dt : TopData n r)
    {N N' : Lats k n m} (h : ∀ i, N i ≤ N' i) {b g : ZMod n → Vc k m} (hz : InZZ D Dt N b g) :
    InZZ D Dt N' b g := by
  intro i
  obtain ⟨h0, h1, h2, h3⟩ := hz i
  refine ⟨h0, sh_le_sh 1 (h i) h1, fun hG => sh_le_sh _ (h i) (h2 hG), fun hB => ?_⟩
  obtain ⟨hb, x, hx, hx'⟩ := h3 hB
  exact ⟨sh_le_sh _ (pull_le_pull _ (h (i - 1))) hb, x, h i hx, sh_le_sh _ (h i) hx'⟩
end GlobalTheory.Models.AdmBound
