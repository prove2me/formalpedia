-- Prove2me | Definitions.hex_9e.hex_81.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_GTiedFOfIsRecCEv
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_GTiedFOfIsRecCEv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:37:54.646425+00:00
-- url     : https://prove2.me/theorems/9e813778-e40a-51f2-bdbe-e9aadac66405
-- title:
--   GTied FOf Is Rec CEv
-- statement:
--   Definitions and structural lemmas for GTied FOf Is Rec CEv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/GTiedFOfIsRecCEv.lean

import Definitions.hex_c1.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_FullTiedCBase
import Definitions.hex_4f.hex_ec.Def_Formalism_LocalToGlobal_GroupLattices_LinkGConcreteNoKer
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Definitions.hex_c6.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieIwLevTieOf
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_ac.hex_2b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_SelfDualAtColLevel
import Theorems.hex_7d.hex_dc.Thm_Formalism_L2_G_CmpHyp0P_toHyp0
import Theorems.hex_f5.hex_cc.Thm_Formalism_L2_G_Cmp_CmpHyp0_toHyp
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_25.hex_a6.Thm_Formalism_L2_G_pos_C
import Theorems.hex_a6.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_H0
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
namespace Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
inductive IsRecC (D : D7) (Gt : GatTies D) (c : LatCmp D) : Prop
  | intro
    (D0 : D7)
    (sc : Scale)
    (Lc : ∀ u, ColLevel D0.R D0.host.F D0.host.E D0.sp D0.host.g (D0.mem u).C (D0.mem u).A (D0.clsLat u))
    (I : ∀ u (w : D0.what₂.places.Pl), GIdx D0.host (D0.mem u).A.T (D0.what₂.places.resChar w) →
      LocId (Lc u) (D0.what₂.places.resChar w) (nOrb (zH D0.R.toFrame (hP D0 (D0.what₂.places.resChar w))))
      (WQ (D0.what₂.places.resChar w) (nFr D0 (D0.what₂.places.resChar w)))
      (QQ (D0.what₂.places.resChar w) (nFr D0 (D0.what₂.places.resChar w))))
    (ψ : ∀ u (w : D0.what₂.places.Pl), GIdx D0.host (D0.mem u).A.T (D0.what₂.places.resChar w) →
      Formalism.L2.Herm.awayFrom₂ (Lc u) (D0.what₂.places.resChar w) →* (ORec D0 w (nFr D0 (D0.what₂.places.resChar w)))ˣ)
    (hd : ∀ u w h, ((packC D0 Lc I ψ u w h).gat (rSc sc D0.R.k (D0.what₂.places.resChar w))
      (epSc D0.R sc 1 (D0.what₂.places.resChar w))).d = Module.finrank ℂ (D0.mem u).A.Mu0)
    (H0 : Formalism.L2.Herm.Herm0 (recC D0 sc 1 Lc I ψ hd))
    (hL : ∀ u, H0.lev0 u = Lc u)
    (T : ∀ u : D0.what₂.Word, Forms0 (recC D0 sc 1 Lc I ψ hd) u)
    (B : GL (Fin D0.R.k) D0.host.E)
    (hBs : Cmp.StdB (recC D0 sc 1 Lc I ψ hd) B)
    (hB : ∀ u w hg (w' : HeightOneSpectrum (𝓞 D0.host.F)) (h : ((D0.what₂.places.resChar w : ℕ) : 𝓞 D0.host.F) ∈ w'.asIdeal),
      (I u w hg).fr w' h = bc (((RingHom.fst _ _).comp ((I u w hg).spl w' h).toRingHom).comp
      (inclE (F := D0.host.F) (w'.adicCompletion D0.host.F))) B)
    (iK : ∀ u (w : D0.what₂.places.Pl), GIdx D0.host (D0.mem u).A.T (D0.what₂.places.resChar w) →
      KfRec D0 w (nFr D0 (D0.what₂.places.resChar w)) →+* ℂ_[D0.what₂.places.resChar w])
    (lam : ∀ u (w : D0.what₂.places.Pl), GIdx D0.host (D0.mem u).A.T (D0.what₂.places.resChar w) →
      (algebraicClosure ℚ ℂ) →+* ℂ_[D0.what₂.places.resChar w])
    (hK : ∀ u w hg (z : D0.what₂.LL), iK u w hg (embRec D0 w (nFr D0 (D0.what₂.places.resChar w)) z) =
      lamV (lam u w hg) (D0.what₂.embLL z))
    (hPos : ∀ u w hg, (packC D0 Lc I ψ u w hg).posOK (iK u w hg) (lam u w hg))
    (CH : CmpHyp0P T (gatTiesC D0 sc 1 Lc I ψ hd) (cmpInC D0 sc 1 Lc I ψ hd H0 hL B hBs hB))
    (eq : (⟨D, Gt, c⟩ : Σ D : D7, GatTies D × LatCmp D) =
      ⟨recC D0 sc 1 Lc I ψ hd, gatTiesC D0 sc 1 Lc I ψ hd,
      Cmp.latCmpC T (gatTiesC D0 sc 1 Lc I ψ hd) (cmpInC D0 sc 1 Lc I ψ hd H0 hL B hBs hB)
        (CH.toHyp0 fun u w hg v s x => pos_C D0 sc 1 Lc I ψ hd H0 hL B hBs hB iK lam hK hPos u w hg v s x).toHyp⟩)
    : IsRecC D Gt c
def IsRecCEv : FamClass := fun Fm =>
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (i : Fm.Ix x) (hx : Fm.x1 < x), IsRecC (Fm.D x i) (Fm.gatT x i) (Fm.ex x hx i).cmp
def IsRecCF : FamClass := fun Fm => ∀ x i (hx : Fm.x1 < x), IsRecC (Fm.D x i) (Fm.gatT x i) (Fm.ex x hx i).cmp
end Formalism.L2.G


