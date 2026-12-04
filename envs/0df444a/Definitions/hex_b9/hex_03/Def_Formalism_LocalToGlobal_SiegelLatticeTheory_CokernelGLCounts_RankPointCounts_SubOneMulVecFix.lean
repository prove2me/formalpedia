-- Prove2me | Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:49:34.683637+00:00
-- url     : https://prove2.me/theorems/b903cd8a-5b2d-59fc-985e-b8865ea2837d
-- title:
--   Sub One Mul Vec Fix
-- statement:
--   Definitions and structural lemmas for Sub One Mul Vec Fix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SubOneMulVecFix.lean

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_90.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SmatUnitary
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
import Theorems.hex_a0.hex_45.Thm_Formalism_L2_SG_Pf_UkEmb_smat_inv
import Theorems.hex_19.hex_58.Thm_Formalism_L2_SG_Pf_UkEmb_smat_unitary
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
namespace PI.SchurPlaces.Geo
open PI.SchurPlaces Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Lin
variable {n k : ℕ} (ε : Fin n → Bool)
end Lin
section Rat
variable {D : D7} (X : HidaSetting D)
abbrev rvc (v : InfinitePlace X.B.I.F) (p : (VS D).V) : Fin X.B.I.n → ℂ := rv X.B.I v (X.crd p)
end Rat
section Main
def sUg {n k : ℕ} (ε : Fin n → Bool) (wf : Fin k → Fin n → ℂ)
    (hon : ∀ a b, hJ ε (wf a) (wf b) = if a = b then 1 else 0) (G : Matrix (Fin k) (Fin k) ℂ) (hG : Gᴴ * G = 1) :
    Formalism.REAL.UJ ε :=
  ⟨⟨smat (Formalism.REAL.Jm ε) wf G, Formalism.REAL.Jm ε * (smat (Formalism.REAL.Jm ε) wf G)ᴴ * Formalism.REAL.Jm ε,
    mul_eq_one_comm.1 (smat_inv _ _ (Formalism.REAL.Jm_mul_self _) (Formalism.REAL.Jm_conjTranspose _) G hG hon),
    smat_inv _ _ (Formalism.REAL.Jm_mul_self _) (Formalism.REAL.Jm_conjTranspose _) G hG hon⟩,
    smat_unitary _ _ hon (Formalism.REAL.Jm_conjTranspose _) G hG⟩
end Main
end PI.SchurPlaces.Geo


