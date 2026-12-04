-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntLat.dd_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:20:41.352772+00:00
-- url     : https://prove2.me/submissions/bfe02ac0-c0e4-4720-9427-17fc9d85a499

import Mathlib
import Definitions.hex_37.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemDdPowMulQd
import Definitions.hex_bc.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLocGlob
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_55.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NegOnePowMulSelf
import Theorems.hex_99.hex_bc.Thm_Formalism_HermitianLatticeCounting_P_IntegralityLocalGlobal_locGlob
import Theorems.hex_f9.hex_33.Thm_Formalism_L2_SG_Pf_StabIntSh_locGlob
import Theorems.hex_93.hex_7e.Thm_Formalism_L2_SG_Pf_StabIntSh_locMem_conj
import Theorems.hex_8c.hex_c9.Thm_Formalism_L2_SG_Pf_StabIntSh_shapeNZ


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (hA : ∀ q, Agree δ M q)
include hA
namespace Formalism.L2.SG.Pf.StabIntLat
theorem _root_.solution {h : ℕ} (hk : h ≤ D.R.rS) {x : D.host.E} (hx : x ∈ ddPow D h) : D.conjF x ∈ ddPow D h := by
  rw [← locGlob _ (shapeNZ.1 h)] at hx ⊢
  exact fun p => locMem_conj δ M hA p hk (hx p)
end Formalism.L2.SG.Pf.StabIntLat
