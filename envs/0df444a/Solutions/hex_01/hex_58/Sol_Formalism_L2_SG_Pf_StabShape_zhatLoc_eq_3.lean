-- Prove2me | solution 3 for Formalism.L2.SG.Pf.StabShape.zhatLoc_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:59:04.064918+00:00
-- url     : https://prove2.me/submissions/78cd40e8-7a38-4287-87fe-6bca5e594141

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
import Theorems.hex_65.hex_99.Thm_Formalism_L2_SG_CntLocal_zhatLoc_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
open Formalism.L2.SG.PairVal Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
theorem solution (p : PlF D) (Z : MatZ D) :
    ZhatLoc M δ p Z = zLoc (D.s.atP p).ιE ((M p).L.cj : (D.s.atP p).Ep →+* (D.s.atP p).Ep) (frFac δ p) Z := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold D.s.atP; try unfold frFac; first | rfl | ring | abel | norm_num | simp_all | grind)
