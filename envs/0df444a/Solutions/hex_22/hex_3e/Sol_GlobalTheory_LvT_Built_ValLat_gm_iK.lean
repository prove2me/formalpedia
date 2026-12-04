-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.gm_iK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:15:12.583491+00:00
-- url     : https://prove2.me/submissions/192e9424-5344-4be0-9a0b-c1a3f7415679

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution (w : D.what₂.places.Pl) (v : B.ch.A.vT) (g : GL (Fin (D.R.N i)) B.E) :
    gm R w v (Matrix.GeneralLinearGroup.map (R.iK v).toRingHom g) =
      if B.Z.seenP w then inside₂ _ _ (Formalism.UG.bc (B.emb (B.Z.tauOf w (B.pr v))) g)
      else Formalism.UG.bc ((B.emb (B.Z.tauOf w (B.pr v))).comp (starRingEnd B.E)) g := by
  unfold gm
  split_ifs with hs
  · congr 1
    refine Units.ext (Matrix.ext fun a b => ?_)
    exact (jj_iK R w v _).trans (by rw [if_pos hs]; rfl)
  · refine Units.ext (Matrix.ext fun a b => ?_)
    exact (jj_iK R w v _).trans (by rw [if_neg hs]; rfl)
end GlobalTheory.LvT.Built.ValLat
