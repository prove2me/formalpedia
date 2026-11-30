-- Prove2me | Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T09:07:59.828605+00:00
-- url     : https://prove2.me/theorems/3f9bfa7a-3f6f-4c9c-ba9c-6cd883ee82cf
-- title:
--   Period Lower Bounds
-- statement:
--   Definitions and structural lemmas for Period Lower Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/PeriodLowerBounds.lean

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain
open scoped BigOperators
def perBound {D : D7} (L : SizeData₂ D) (X : ErrX D) (C1 : ℝ) (i : Fin 2) (u : D.what₂.Word)
    (w : D.what₂.places.Pl) : ℝ :=
  -(∑ j ∈ SizeData₂.lifts D, vNN X i u j w) -
    C1 * ((D.R.f : ℝ) * ((D.R.m : ℝ) * (D.R.N D.R.m : ℝ) * ((D.R.N D.R.m : ℝ) + (D.R.t : ℝ)) +
      (D.R.m : ℝ) ^ 3 * L.etaSz))
def PerGe_vw (D : D7) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (φ : (D.div.Nu u).V)
    (F : D.what₂.Amb μ) (s : ℝ) : Prop :=
  ∃ y : D.what₂.LL, D.what₂.embLL y = D.what₂.perCol u μ (D.jN u φ) F ∧
    (y = 0 ∨ s ≤ (vAdd (D.plEq w) y : ℝ))
def ExpLe {D : D7} (L : SizeData₂ D) (X : ErrX D) (C1 : ℝ) : Prop :=
  ∀ (i : Fin 2) (w : D.what₂.places.Pl), D.what₂.places.resChar w = D.host.g i → ∀ u : D.what₂.Word,
    L.sg u w ≤ perBound L X C1 i u w
def PeriodBound {D : D7} (L : SizeData₂ D) (X : ErrX D) (C1 : ℝ) : Prop :=
  ∀ (i : Fin 2) (w : D.what₂.places.Pl), D.what₂.places.resChar w = D.host.g i → ∀ u : D.what₂.Word,
    D.what₂.places.resChar w ≠ (D.mem u).A.T → ∀ μ : D.what₂.Tup, DV.Used D μ →
    ∀ φ ∈ DV.MramL D u, ∀ F ∈ (D.what₂.Mtilde μ).carrier,
      PerGe_vw D u μ w φ F (DV.ur D w (perBound L X C1 i u w))
def LinkRam {D : D7} (L : SizeData₂ D) : Prop :=
  ∀ (i : Fin 2) (w : D.what₂.places.Pl), D.what₂.places.resChar w = D.host.g i → ∀ u : D.what₂.Word,
    ∀ μ : D.what₂.Tup, DV.Used D μ → ∀ φ ∈ DV.MramL D u, ∀ F ∈ (D.what₂.Mtilde μ).carrier,
      PerGe_vw D u μ w φ F (DV.ur D w (L.sg u w))
def LinkNu {D : D7} (L : SizeData₂ D) : Prop :=
  ∀ (i : Fin 2) (w : D.what₂.places.Pl), D.what₂.places.resChar w = D.host.g i → ∀ u : D.what₂.Word,
    ∀ φ ∈ L.NuLat u, ∀ F ∈ (D.what₂.Mtilde (D.what₂.muAt w)).carrier,
      PerGe_vw D u (D.what₂.muAt w) w φ F (DV.ur D w (L.sg u w))
def ErrorExponentStatement (D : D7) (L : SizeData₂ D) (X : ErrX D) (lev : LevelData D) (K : Consts) (c : ErrC) (C1 : ℝ) : Prop :=
  L.FDef → ErrDefs D L X lev K c → 2 * C1 ≤ c.g →
    ExpLe L X C1 ∧ (PeriodBound L X C1 → LinkRam L ∧ (DV.NuDef D L → LinkNu L))
def Stmt : Prop :=
  ∀ (D : D7) (L : SizeData₂ D) (X : ErrX D) (lev : LevelData D) (K : Consts) (c : ErrC) (C1 : ℝ), ErrorExponentStatement D L X lev K c C1
def FamilyErrorExponentBound {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) : Prop :=
  2 * C1 ≤ Fm.cX.err.g → ∀ (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x),
    ExpLe (Fm.L x i) (Fm.ex x hx i).errX C1 ∧
      (PeriodBound (Fm.L x i) (Fm.ex x hx i).errX C1 → LinkRam (Fm.L x i) ∧ LinkNu (Fm.L x i))
end GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
end


