-- Prove2me | Definitions.hex_56.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:13:41.779716+00:00
-- url     : https://prove2.me/theorems/56fd8d47-1b4a-562d-b8e1-fefb7a5412c8
-- title:
--   Tied Cls
-- statement:
--   Definitions and structural lemmas for Tied Cls, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/TiedCls.lean

import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Theorems.hex_3f.hex_f2.Thm_Formalism_L2_G_Cmp_CmpHypR_hyp
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_36.hex_a4.Thm_Formalism_L2_G_RelativeIndexFlags_blockRationality_holds
import Theorems.hex_0c.hex_5b.Thm_Formalism_MainNotions_G_KAat_IsCG_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
namespace Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.MainNotions.G.CmpJ
variable {D : D7} {c : LatCmp D} {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
  {I : CmpJIn Tw u μ w h Lv}
def tieAt (X : LabIn I) (H : CmpJHyp c I) (Gt : GatTies D) :
    TieAt c Tw u μ w h (chainAt H Gt) Formalism.L2.G.RelativeIndexFlags.blockRationality_holds Gt where
  lab := labAt X H
  inp := I
  hyp := H
  ch := (kaAt X H Gt).cmp_K
variable {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Dx : DivX D} {cX : ExtraC}
structure ChFam (E : Extra D L hT Gi Gl K Dx cX) where
  Lv : ∀ (_ : D.what₂.Tup) u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)), Levels (Gl.Fl u w hg)
  I : ∀ (μ : D.what₂.Tup), DV.Used D μ → ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    D.what₂.places.resChar w ∉ Dx.Qp μ → CmpJIn E.tw u μ w hg (Lv μ u w hg)
  H : ∀ μ hU u w hg hq, CmpJHyp E.cmp (I μ hU u w hg hq)
  X : ∀ μ hU u w hg hq, LabIn (I μ hU u w hg hq)
open Classical in

def ChFam.ch {E : Extra D L hT Gi Gl K Dx cX} (F : ChFam E) (μ : D.what₂.Tup) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) : Chain (F.Lv μ u w hg) :=
  if hh : DV.Used D μ ∧ D.what₂.places.resChar w ∉ Dx.Qp μ then chainAt (F.H μ hh.1 u w hg hh.2) hT else ⟨fun _ => 0⟩
theorem ChFam.ch_eq {E : Extra D L hT Gi Gl K Dx cX} (F : ChFam E) (μ : D.what₂.Tup) (hU : DV.Used D μ) (u : D.what₂.Word)
    (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (hq : D.what₂.places.resChar w ∉ Dx.Qp μ) :
    F.ch μ u w hg = chainAt (F.H μ hU u w hg hq) hT := dif_pos ⟨hU, hq⟩
def ChFam.LC {E : Extra D L hT Gi Gl K Dx cX} (F : ChFam E) : D.what₂.Tup → ∀ u (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)), Σ Lv : Levels (Gl.Fl u w hg), Chain Lv :=
  fun μ u w hg => ⟨F.Lv μ u w hg, F.ch μ u w hg⟩
def ChFam.ka {E : Extra D L hT Gi Gl K Dx cX} (F : ChFam E) (μ : D.what₂.Tup) (hU : DV.Used D μ) (u : D.what₂.Word)
    (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (hq : D.what₂.places.resChar w ∉ Dx.Qp μ) :
    TwTie.KerAtMu D E.cmp E.tw u μ w hg (F.ch μ u w hg) :=
  kaAtAny (F.X μ hU u w hg hq) (F.H μ hU u w hg hq) hT (F.ch μ u w hg) (by
    rw [F.ch_eq μ hU u w hg hq]
    exact (kaAt (F.X μ hU u w hg hq) (F.H μ hU u w hg hq) hT).cmp_K)
def ChFam.tied {E : Extra D L hT Gi Gl K Dx cX} (F : ChFam E) (e0 : ∀ u, E.tw.e0 u D.what₂.mu0 = E.tw.eMu0 u 0 (Nat.zero_le _)) :
    TwTie.TwistedUnitaryExtraData E where
  LC := F.LC
  ker := fun μ hU u w hg hq => F.ka μ hU u w hg hq
  twisted_e0_at_mu0_eq_eMu0 := e0
end Formalism.MainNotions.G.KAat
end


