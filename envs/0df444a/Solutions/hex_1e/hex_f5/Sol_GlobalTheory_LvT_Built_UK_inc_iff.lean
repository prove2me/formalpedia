-- Prove2me | solution 1 for GlobalTheory.LvT.Built.UK.inc_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:16:44.287195+00:00
-- url     : https://prove2.me/submissions/98dcb05f-acd1-4b32-b440-814126aafd7d

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_1b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeLawPointKernelOfCoefficientKernel
import Theorems.hex_fa.hex_82.Thm_GlobalTheory_LvT_Built_UK_Corr_eq_iff
import Theorems.hex_95.hex_51.Thm_GlobalTheory_LvT_Built_UK_Corr_inc_iff
import Theorems.hex_91.hex_7e.Thm_GlobalTheory_LvT_Built_UK_above_iff
import Theorems.hex_ce.hex_b5.Thm_GlobalTheory_LvT_Built_UK_corr_pt
import Theorems.hex_84.hex_fa.Thm_GlobalTheory_LvT_Built_UK_fst_of_off

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.UK
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Pts
open Formalism.HermitianLatticesTheory (localization₂)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
namespace GlobalTheory.LvT.Built.UK
theorem _root_.solution {b : (B.I.S i).β} (v : B.ch.A.vT) {d d' : (B.I.S i).D b} (ho : (sp.off b).r d d') :
    M.Inc v (R.pt b d) (R.pt b d') ↔ Above (B.J.A i) b (B.pr v) d d' := by
  rw [above_iff sp (B.hJ.tied i) (B.pr v) ho]
  constructor
  · rintro ⟨-, h2, h3⟩
    exact ⟨fun (Q : B.ch.A.vT) hQ => ((corr_pt R b d' Q).eq_iff (corr_pt R b d Q)).1 (h2 Q hQ),
      ((corr_pt R b d v).inc_iff (corr_pt R b d' v)).1 h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨(fst_of_off R ho).symm, fun Q hQ => ((corr_pt R b d' Q).eq_iff (corr_pt R b d Q)).2 (h2 Q hQ),
      ((corr_pt R b d v).inc_iff (corr_pt R b d' v)).2 h3⟩
end GlobalTheory.LvT.Built.UK
