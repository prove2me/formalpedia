-- Prove2me | Definitions.hex_a1.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_WeightLevelZeroEqOne
-- name    : Formalism_LocalToGlobal_GlobalTheory_WeightLevelZeroEqOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T05:04:45.604252+00:00
-- url     : https://prove2.me/theorems/a1a6c2da-e05d-5736-af22-955023351dd5
-- title:
--   Weight Level Zero Eq One
-- statement:
--   Definitions and structural lemmas for Weight Level Zero Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/WeightLevelZeroEqOne.lean

import Definitions.hex_45.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllCancelInv
import Definitions.hex_64.hex_46.Def_Formalism_LocalToGlobal_GlobalTheory_GramNDetNe
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_f4.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_Zc_det_ne
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
namespace Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms Formalism.MainNotions.GlobalTheoryTheory.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (T : Forms0 D u) (B : ColBase D u)
def oc (v : InfinitePlace D.what₂.LL) (c : (D.mem u).C.cls 0) :
    Frames (gramC (gramN D 0 (Nat.zero_le _)) (embS D v.embedding)) :=
  (⟨fun τ => (Zc B v c τ)ᵀ, fun τ => by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 (Zc_det_ne B v c τ)⟩ :
    {y : D.what₂.Tau → Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) ℂ // ∀ τ, IsUnit (y τ).det})
def termN (v : InfinitePlace D.what₂.LL) (x : ((D.fm u).lat 0).V) (c : (D.mem u).C.cls 0)
    (o : Frames (gramC (gramN D 0 (Nat.zero_le _)) (embS D v.embedding))) : ℝ :=
  ((D.mem u).C.wt 0 c).re * (∏ τ, ‖(o.1 τ).det‖ ^ (2 * shiftOf (lamT u 0) τ)) *
    (Formalism.L2.Forms.nfAll ((D.fm u).lam 0) (subP o.1 (MvPolynomial.map v.embedding (co0 T x c)))
      (subP o.1 (MvPolynomial.map v.embedding (co0 T x c)))).re
end Formalism.L2.GlobalTheoryTheory.ColValS


