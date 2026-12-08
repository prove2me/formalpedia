-- Prove2me | solution 3 for LateralTheory.EtaleTrace.res_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:12:42.904481+00:00
-- url     : https://prove2.me/submissions/ed8564b9-505f-47c3-9543-c2fccf6d2d39

import Definitions.hex_a6.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionsDeterminedByPointsOfProper
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_d3.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionsGlueOfForgetIsSheaf
import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleTrace
theorem solution {q : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (c : ℕ) (x : Sec (tw q 0) U) :
    Sec.res g (c • x) = c • Sec.res g x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Sec.res; first | rfl | omega | ring | norm_num | simp_all | grind)
