-- Prove2me | Definitions.hex_f7.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionOfIntro
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionOfIntro
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:15:01.3063+00:00
-- url     : https://prove2.me/theorems/f772cb5b-5d7d-5425-a5bd-33e218c95f4e
-- title:
--   Position Of Intro
-- statement:
--   Definitions and structural lemmas for Position Of Intro, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PositionOfIntro.lean

import Mathlib
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_ae.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsHalfPtIff
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_21.hex_95.Thm_Formalism_L2_Forms_Joint_to0
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Top.Bl
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
def PrePin (P : Pre) : Prop :=
  letI := P.host.cmStar; ∀ (a : Fin P.sp.X'.rank) (b : Fin (P.sp.X P.R.m).rank), (a : ℕ) = b →
    P.sp.iX' (P.sp.X'.frame a) = (P.sp.X P.R.m).frame b
def KPx : BaseP := fun B f => (∃ δ : Fld.FieldDat B.toPre, B.KsExact δ f) ∧ PrePin B.toPre
structure ColW (B : Base) (f : Fr B.toPre) (T : TwDat B) : Type 1 where
  px : PreX B.toPre
  I : ColIn B px
  ok : I.Ok
  C_eq : I.C = f
  S_eq : I.S = {p | p ∈ offSet B.toPre ∧ p ≠ B.host.pde ∧ p ≠ B.host.pde'}
  xi_range : Set.range I.xi = T.set f
  pins : TC.Pins B px
  l : TC.Laws I
  l0 : TC.Law0 I l
  δ : Fld.FieldDat B.toPre
  exact : B.KsExact δ f
  fld : GlobalTheory.Mem.Per.FieldOK B.host B.embLL B.embE
  val : ∀ C W V S N G, ValLL0 (assemble B C W V S N G) (Fr.at ⟨B, C, W, V, S, N, G⟩ f)
namespace ColW
variable {B : Base} {f : Fr B.toPre} {T : TwDat B} (w : ColW B f T)
abbrev C : Cols B := TC.cols w.I w.l
abbrev Lt : Type _ := TC.Later B w.C
abbrev st (Z : w.Lt) : Stages := ⟨B, w.C, Z.W, Z.V, Z.S, Z.N, Z.G⟩
abbrev D (Z : w.Lt) : D7 := TC.rec7 w.I w.l Z
abbrev tw (Z : w.Lt) : TwForms (w.D Z) := TC.tw w.I w.l w.l0 Z
end ColW
abbrev WP : Type 1 := ∀ (_ : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B), ColW B f T → Prop
abbrev ZP : Type 1 := ∀ (_ : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T), w.Lt → Prop
abbrev CP : Type 1 :=
  ∀ (K : Ctx) (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : ColW B f T) (Z : w.Lt), V4.Core K (w.st Z) f T → Prop
def positionOf (P : CP) : V4.Slot := fun K X f T c =>
  ∃ (w : ColW X.B f T) (Z : w.Lt) (c' : V4.Core K (w.st Z) f T), P K X.B f T w Z c' ∧
    (⟨X.C, ⟨X.W, X.V, X.S, X.N, X.G⟩, c⟩ : Σ (C : Cols X.B) (Y : TC.Later X.B C), V4.Core K ⟨X.B, C, Y.W, Y.V, Y.S, Y.N, Y.G⟩ f T) =
      ⟨w.C, Z, c'⟩
def HasZ (P : ZP) : WP := fun K B f T w => ∃ Z : w.Lt, P K B f T w Z
def HasC (P : CP) : WP := fun K B f T w => ∃ (Z : w.Lt) (c : V4.Core K (w.st Z) f T), P K B f T w Z c
def StepW (p q : WP) : Prop :=
  Step KPx (fun _ _ _ _ => True) fun K B f T => ∀ w : ColW B f T, p K B f T w → q K B f T w
structure ColT {B : Base} {f : Fr B.toPre} {T : TwDat B} (w : ColW B f T) (Z : w.Lt) : Type 1 where
  C : Formalism.L2.Forms.ColsTiedSym (w.D Z)
  std : TC.StdC w.I w.l Z C
  stdLv : ∀ u, TC.StdLvC w.I w.l Z u (C.forms u)
  full : Formalism.L2.Forms.ColsFullS C
  stdDt : TC.StdDt w.I w.l Z full.1.base.dt
  Gt : GatTies (w.D Z)
  cmp : LatCmp (w.D Z)
  g : Formalism.L2.G.GroupCompatibilityAll (w.D Z) Gt cmp
  herm_eq : g.herm = full.1.to0
  forms_eq : g.forms = fun u => (C.forms u).to0
  gpl : Formalism.L2.Herm.SymmetricGroupCompatibleAtPlaces (w.D Z) full.1.base.toHermColsCh full.1.g Gt
def GIs (K : Ctx) {B : Base} {f : Fr B.toPre} {T : TwDat B} (w : ColW B f T) (G : GJStage B w.C) : Prop :=
  ∀ W V S N, Formalism.L2.Theta.VolTieG (w.D ⟨W, V, S, N, G⟩) ∧ GatNum K.s (w.D ⟨W, V, S, N, G⟩) ∧ Nonempty (ColT w ⟨W, V, S, N, G⟩)
structure ColT.Objs {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} (t : ColT w Z)
    (c : V4.Core K (w.st Z) f T) : Prop where
  xi : c.xi = w.I.xi
  lev : c.O.lev = t.full.1.base.lev0
  errX : c.O.errX = Formalism.L2.Herm.toErrXS t.full.1
  tw : c.O.tw = w.tw Z
  gatT : c.O.gatT = t.Gt
  cmp : c.O.cmp = t.cmp
end GlobalTheory.Mem.Top.Bl
end


