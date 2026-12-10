-- Prove2me | Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T13:34:15.20392+00:00
-- url     : https://prove2.me/theorems/ff51d55d-c7ea-5cc4-bf63-6b59bd8bb5eb
-- title:
--   Map Base Tied Sel
-- statement:
--   Definitions and structural lemmas for Map Base Tied Sel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MapBaseTiedSel.lean

import Mathlib
import Definitions.hex_95.hex_54.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ColumnCompatibleSelection
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_d1.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_NonzeroIndexPlaceIndepConstants
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_be.hex_24.Thm_GlobalTheory_CubeFace_face
import Theorems.hex_80.hex_bf.Thm_GlobalTheory_EX_SpaceAt_base
import Theorems.hex_66.hex_09.Thm_GlobalTheory_EX_TieCore_base
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_96.hex_e8.Thm_GlobalTheory_GLm_MirSum_base
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.EX GlobalTheory.EX.OB
namespace GlobalTheory.Fc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Point
variable {D : D7} {O : Obj D} {c : ℝ}
def Bundle.TiePins (b : Bundle D O c) (Rr : RealRec b.B.Q) : Prop :=
  PsiPPTie D b.P.P0 b.P.ψ0 b.P.Ps b.P.ψs b.P.I.eG ∧ RealPins3 b.B.Q ∧ ∃ pins : RealPins b.B.Q, RealRecPins pins Rr
abbrev Bundle.Comparison₂ (b : Bundle D O c) : Type 1 := {Rr : RealRec b.B.Q // b.TiePins Rr}
abbrev Bundle.mkTie (b : Bundle D O c) (Rr : RealRec b.B.Q) (psi : PsiPPTie D b.P.P0 b.P.ψ0 b.P.Ps b.P.ψs b.P.I.eG)
    (pins : RealPins b.B.Q) (pins3 : RealPins3 b.B.Q) (recPins : RealRecPins pins Rr) : b.Comparison₂ :=
  ⟨Rr, psi, pins3, pins, recPins⟩
theorem Bundle.Comparison₂.psi {b : Bundle D O c} (t : b.Comparison₂) : PsiPPTie D b.P.P0 b.P.ψ0 b.P.Ps b.P.ψs b.P.I.eG := t.2.1
theorem Bundle.Comparison₂.pins3 {b : Bundle D O c} (t : b.Comparison₂) : RealPins3 b.B.Q := t.2.2.1
theorem Bundle.Comparison₂.pins {b : Bundle D O c} (t : b.Comparison₂) : RealPins b.B.Q := let ⟨h, _⟩ := t.2.2.2; h
theorem Bundle.Comparison₂.recPins {b : Bundle D O c} (t : b.Comparison₂) : RealRecPins t.pins t.1 := let ⟨_, h⟩ := t.2.2.2; h
@[reducible] def Bundle.part (b : Bundle D O c) (t : b.Comparison₂) : Ind.Part D O c where
  R := b.R
  S := b.S
  P := b.P
  pin := b.pin
  DH := b.DH
  Dcf := b.C.c.face
  Spf := b.C.Sp
  ok1 := b.C.ok1
  B := b.B
  Rr := t.1
  psi := t.psi
  pins := t.pins
  muDef := t.pins3.muDef
  recPins := t.recPins
example (b : Bundle D O c) (t : b.Comparison₂) : (b.part t).B = b.B := rfl
example (b : Bundle D O c) (t : b.Comparison₂) : (b.part t).P = b.P := rfl
example (b : Bundle D O c) (t : b.Comparison₂) : (b.part t).Rr = t.1 := rfl
example (b : Bundle D O c) (t : b.Comparison₂) : Ind.PRB D O c (b.part t) ↔ RowsB b.B := Iff.rfl
example (b : Bundle D O c) (t : b.Comparison₂) : (b.part t).pt.R = b.B.Q.Rl := rfl
end Point
def HasTie : BdP Bundle := fun _ _ _ b => Nonempty b.Comparison₂
abbrev TiedBundle : BdT := fun D O c => Σ b : Bundle D O c, b.Comparison₂
abbrev TiedBundle.base : ∀ D O c, TiedBundle D O c → Bundle D O c := fun _ _ _ b => b.1
abbrev TiedBundle.part : ∀ D O c, TiedBundle D O c → Ind.Part D O c := fun _ _ _ b => b.1.part b.2
abbrev LkT.onTied (Lk : LkT Bundle) : LkT TiedBundle := fun K β c b => Lk K β c b.1
section Sel
variable {𝒜 : FamClass}
abbrev TieSel (σ : RawSel Bundle 𝒜) : Type 1 :=
  ∀ {eps : ℝ} (Fm : FamP eps) (hc : 𝒜 Fm) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x), (σ Fm hc x hx i).Comparison₂
def compatibleSelection (σ : RawSel Bundle 𝒜) (τ : TieSel σ) : RawSel TiedBundle 𝒜 :=
  fun Fm hc x hx i => ⟨σ Fm hc x hx i, τ Fm hc x hx i⟩
def partSel (σ : RawSel Bundle 𝒜) (τ : TieSel σ) : RawSel Ind.Part 𝒜 :=
  fun Fm hc x hx i => (σ Fm hc x hx i).part (τ Fm hc x hx i)
def tieSelOf {σ : RawSel Bundle 𝒜} (h : AtAll HasTie 𝒜 σ) : TieSel σ :=
  fun Fm hc x hx i => Classical.choice (h Fm hc x hx i)
end Sel
section Construction₂
open GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Q Q' : V4.Slot} {Lk : LkT Bundle}
theorem Row.onTied {H : ∀ 𝒜 : FamClass, RawSel Bundle 𝒜 → Prop} (h : Row Q Lk H) :
    Row Q Lk.onTied fun 𝒜 σ => H 𝒜 (RawSel.map TiedBundle.base σ) :=
  Row.map (Bd := TiedBundle) TiedBundle.base (fun _ _ _ _ _ t => t) (fun _ _ _ _ _ t => t) h
end Construction₂
end GlobalTheory.Fc
end


