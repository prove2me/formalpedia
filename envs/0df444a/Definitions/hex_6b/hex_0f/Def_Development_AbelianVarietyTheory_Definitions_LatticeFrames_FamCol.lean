-- Prove2me | Definitions.hex_6b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FamCol
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_FamCol
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T16:54:28.840204+00:00
-- url     : https://prove2.me/theorems/6b0f8e9c-1590-5caa-bccf-76b29259c2e8
-- title:
--   Fam Col
-- statement:
--   Definitions and structural lemmas for Fam Col, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FamCol.lean

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms
open NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.MiS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdForm
variable {B : GlobalTheory.Mem.Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {L : SizeData₂ (I.rec7 l Z)}
  {hT : GatTies (I.rec7 l Z)} {Gi : Formalism.MainNotions.G.Inst (I.rec7 l Z) L} {Gl : Formalism.MainNotions.G.LatInst (I.rec7 l Z)} {Kc : Formalism.MainNotions.G.Consts}
  {Yd : DivX (I.rec7 l Z)} {cX : ExtraC} {ex : Extra (I.rec7 l Z) L hT Gi Gl Kc Yd cX}
def TwStd (W : RealPack ex) : Prop :=
  ∃ (l0 : I.Law0 l) (t : SymmetricTwistedColumnsAtPrimes W.R.T.n.tp W.R.T.cols (I.tw l l0 Z)),
    ex.tw = I.tw l l0 Z ∧ HEq W.R.T.tw t ∧ I.StdTw l Z l0 t
def FamCol {W : RealPack ex} {u : (I.rec7 l Z).what₂.Word} (f : FamCh W u) : Prop :=
  ∃ c₀, PinX I l Z (pk W).ψ (pk W).θ f.g.x f.g.vac c₀ ∧ ∀ t : W.P.T,
    (∃ (Ch₀ : ℕ → Type) (A : TwDat I l Z u (W.P.I.tup t) Ch₀) (ι : ∀ j, (f.col t).Ch j → Ch₀ j) (w : _),
      PinChL (pk W) f.g (f.col t) c₀ A ι w) ∧
    ∃ UT ε, PinTopL (pk W) f.g (lvP W) (t := t) (f.col t) UT ε
end GlobalTheory.AdForm


