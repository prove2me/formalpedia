-- Prove2me | Definitions.hex_8b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeValuationBound
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeValuationBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:34:55.591978+00:00
-- url     : https://prove2.me/theorems/8b589d34-667c-4176-8878-23167202a4a0
-- title:
--   Lattice Valuation Bound
-- statement:
--   Definitions and structural lemmas for Lattice Valuation Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeValuationBound.lean

import Mathlib
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
namespace GlobalTheory.Proof.LatticeValuationBound
section Chain
variable {R : Ranks} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {embLL : LL →+* ℂ}
  {Pl : Rows.Places LL} {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R}
  {C : ColumnChain R Tau hc} {A : ColumnsAtT R C} {P : PeriodMap R C}
def StepCmp (M : MemberForms LL embLL Pl Tau hc C A P) {p : ℕ} {G : GAtP p} {Fl : Fills G} {Lv : Levels Fl}
    (Ch : Chain Lv) (σ : LL →+* G.Kf) (start : (M.lat 0).V → Lv.Fm 0) : Prop :=
  ∃ cmp : ∀ j, (M.lat j).V →ₛₗ[σ] Lv.Fm j,
    (∀ x, cmp 0 x = start x) ∧
    (∀ j, j < R.m → ∀ (x : (M.lat j).V) (y : (M.lat (j + 1)).V),
      M.emb (j + 1) y = C.K j (M.emb j x) → cmp (j + 1) y = Ch.Kz j (cmp j x)) ∧
    (LinearIndependent G.Kf fun a => cmp R.m ((M.lat R.m).b a)) ∧
    Lv.Int R.m ≤ Submodule.span G.O (cmp R.m '' ((M.lat R.m).L : Set (M.lat R.m).V))
end Chain
variable {D : D7}
def CmpRef (c : LatCmp D) (Dx : DivX D) {Y : LatInst D} (W : TwLoc D Y) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    D.what₂.places.resChar w ∉ Dx.Qp D.what₂.mu0 →
    StepCmp (D.fm u) (W.LC D.what₂.mu0 u w hg).2 (c.embW u w hg) (fun x => c.cmp u w hg x)
def CmpTwAt (c : LatCmp D) (T : TwForms D) {Y : LatInst D} (W : TwLoc D Y) (μ : D.what₂.Tup) (u : D.what₂.Word)
    (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) : Prop :=
  StepCmp (T.fm u μ) (W.LC μ u w hg).2 (c.embW u w hg) (fun x => c.cmp u w hg ((T.e0 u μ).symm x))
def CmpTw (c : LatCmp D) (Dx : DivX D) (T : TwForms D) {Y : LatInst D} (W : TwLoc D Y) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) μ,
    DV.Used D μ → μ ≠ D.what₂.mu0 → D.what₂.places.resChar w ∉ Dx.Qp μ → CmpTwAt c T W μ u w hg
def RatRef (D : D7) : Prop := ∀ u, ∀ i < D.R.m, (D.fm u).KRat i
def RatTw (T : TwForms D) : Prop :=
  ∀ u μ, DV.Used D μ → μ ≠ D.what₂.mu0 → ∀ i < D.R.m, (T.fm u μ).KRat i
def StepZeroRef (D : D7) : Prop := ∀ u φ, HEq (D.e0Tw u D.what₂.mu0 φ) φ
def CmpTwAll (c : LatCmp D) (Dx : DivX D) (T : TwForms D) {Y : LatInst D} (W : TwLoc D Y) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) μ,
    DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → CmpTwAt c T W μ u w hg
def RatTwAll (T : TwForms D) : Prop := ∀ u μ, DV.Used D μ → ∀ i < D.R.m, (T.fm u μ).KRat i
end GlobalTheory.Proof.LatticeValuationBound
end


