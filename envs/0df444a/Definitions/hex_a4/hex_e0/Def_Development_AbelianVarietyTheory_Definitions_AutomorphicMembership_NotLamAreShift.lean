-- Prove2me | Definitions.hex_a4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLamAreShift
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLamAreShift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:59:38.309981+00:00
-- url     : https://prove2.me/theorems/a4e002a8-f4fa-55ad-a561-7e7471a521f0
-- title:
--   Not Lam Are Shift
-- statement:
--   Definitions and structural lemmas for Not Lam Are Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotLamAreShift.lean

import Mathlib
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.Top.Bl.OXModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical in

def setLam {D : D7} (X : DivX D) (l : ℕ → D.what₂.FT → (D.what₂.LL →+* ℂ) → ℝ) : DivX D :=
  { X with
    logLam := fun j σ e => if e = D.what₂.embLL then Real.log (D.what₂.lamP D.what₂.mu0 j σ) else l j σ e
    logLam_base := fun _ _ => if_pos rfl }
section Reading
open Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type}
  [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3} {X0 : BaseLevelRowSide D}
  {Y : R3.Read (A3 := A3) R.toRealDat F.lv2 X0}
open Classical in

def lamOf (_Z : R3.ReadL R F X0 Y) (lab : D.what₂.FT → A3.fam3.base3.Ix) (j : ℕ) (σ : D.what₂.FT) (e : D.what₂.LL →+* ℂ) : ℝ :=
  if h : j - 1 < D.R.m then
    if D.what₂.isot j σ = ⊥ then 0 else Real.log ((R3.s0Of R F).lam ⟨j - 1, h⟩ A3.A.μ0 (lab σ) (InfinitePlace.mk e))
  else 0
def LamVia (Z : R3.ReadL R F X0 Y) (cOf : D.what₂.FT → A3.fam3.base3.Ix) : Prop :=
  ∀ (i : Fin D.R.m) (c : A3.fam3.base3.Ix), (⨆ σ : {σ : D.what₂.FT // cOf σ = c}, D.what₂.isot ((i : ℕ) + 1) σ.1) =
    Submodule.span ℂ ((Z.jW i) '' ((R3.s0Of R F).Wp i c : Set (Fin ((R3.s0Of R F).dW i) → D.what₂.LL)))
end Reading
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl}
  {p0 : BaseLevelRowSide (w.D Z)}
end GlobalTheory.Mem.Top.Bl.OXModel
end


