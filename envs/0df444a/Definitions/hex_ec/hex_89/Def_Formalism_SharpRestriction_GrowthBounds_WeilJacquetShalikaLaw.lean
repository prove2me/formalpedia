-- Prove2me | Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
-- name    : Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:19:08.396438+00:00
-- url     : https://prove2.me/theorems/ec89203f-5df9-4ff4-bc6a-6935d1c74453
-- title:
--   Weil Jacquet Shalika Law
-- statement:
--   Definitions and structural lemmas for Weil Jacquet Shalika Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WeilJacquetShalikaLaw.lean

import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_44.hex_28.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_DvdCondNIffCls
import Definitions.hex_63.hex_56.Def_Development_AutomorphicArithmetic_OrbitLabellings_NotIsCsOfGIdx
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
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G
namespace Formalism.MainNotions.WeilJacquetShalikaLaw
def VGe (D : D7) (w : D.what₂.places.Pl) {V : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    (Λ : Submodule (𝓞 D.what₂.LL) V) (y : V) (s : ℝ) : Prop :=
  ∃ (a : D.what₂.LL) (z : V), z ∈ locW D.what₂.places w Λ ∧ y = a • z ∧
    (a = 0 ∨ ur D w s ≤ (vAdd (D.plEq w) a : ℝ))
def ColGe0 (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl) (x : ((D.fm u).lat 0).V) (s : ℝ) : Prop :=
  ∃ y : ((D.fm u).lat D.R.m).V, (D.fm u).emb D.R.m y = (D.mem u).C.col ((D.fm u).emb 0 x) ∧
    VGe D w ((D.fm u).lat D.R.m).L y s
def ColGeTw {D : D7} (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
    (x : ((D.fm u).lat 0).V) (s : ℝ) : Prop :=
  ∃ y : ((T.fm u μ).lat D.R.m).V, (T.fm u μ).emb D.R.m y = (D.chTw u μ).col (D.e0Tw u μ ((D.fm u).emb 0 x)) ∧
    VGe D w ((T.fm u μ).lat D.R.m).L y s
def ColGe {D : D7} (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
    (x : ((D.fm u).lat 0).V) (s : ℝ) : Prop :=
  (μ = D.what₂.mu0 → ColGe0 D u w x s) ∧ (μ ≠ D.what₂.mu0 → ColGeTw T u μ w x s)
def Exc (D : D7) (p : ℕ) : Prop := p ∣ D.host.condN * D.host.g 0 * D.host.g 1
variable {D : D7} {L : SizeData₂ D}
open Classical in

def gainS (X : Inst D L) (K : Consts) (p j : ℕ) : ℝ :=
  if (IsResidueClassZero D p ∨ IsSg D p) ∧ ¬ Exc D p then (if IsCs D p then 0 else gainP X K (aL L) (bL L) p j) else 0
open Classical in

def g0S (X : Inst D L) (K : Consts) (p j : ℕ) : ℝ :=
  if IsCs D p then 0 else ∑ t0 ∈ reps X p, max (g0 X K (aL L) (bL L) p j t0) 0
def GainZero (D : D7) (L : SizeData₂ D) (p : ℕ) : Prop :=
  Exc D p ∨ ¬ (IsResidueClassZero D p ∨ IsSg D p) ∨ (IsResidueClassZero D p ∧ hP D p = 0) ∨ L.sc.X'' D.R.n < (p : ℝ) ∨ IsCs D p
def InNP (X : Inst D L) (Y : LatInst D) (K : Consts) (c : LatCmp D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (x : ((D.fm u).lat 0).V) : Prop :=
  (∃ hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w), c.cmp u w hg x ∈ NP X Y K u w hg) ∨
  (VV X K (aL L) (bL L) (D.what₂.places.resChar w) = ∅ ∧ x ∈ LT.Sram D u w)
def FkindA (D : D7) (j p : ℕ) : ℝ := (∑ z ∈ kindA D p, FOrb D j p z) / (nP D p : ℝ)
def vDG (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl) : ℝ :=
  (padicValNat (D.what₂.places.resChar w) (D.mem u).C.DGam : ℝ)
def ES (L : SizeData₂ D) (Xe : ErrX D) (K : Consts) (ce : ErrC) (u : D.what₂.Word) (j : ℕ) (w : D.what₂.places.Pl) : ℝ :=
  Eval L Xe K ce u j w
def lowS (L : SizeData₂ D) (Xe : ErrX D) (K : Consts) (ce : ErrC) (sp : ℝ) (u : D.what₂.Word) (w : D.what₂.places.Pl) : ℝ :=
  (∑ j ∈ SizeData₂.lifts D, (L.F j w - ES L Xe K ce u j w)) + sp * vDG D u w
def totS (X : Inst D L) (K : Consts) (Xe : ErrX D) (ce : ErrC) (sp : ℝ) (u : D.what₂.Word) (w : D.what₂.places.Pl) : ℝ :=
  (∑ j ∈ SizeData₂.lifts D, (gainS X K (D.what₂.places.resChar w) j + L.F j w - ES L Xe K ce u j w)) + sp * vDG D u w
structure TwLoc (D : D7) (Y : LatInst D) where
  LC : D.what₂.Tup → ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    Σ Lv : Levels (Y.Fl u w hg), Chain Lv
  LC_muAt : ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    LC (D.what₂.muAt w) u w hg = ⟨Y.Lv u w hg, Y.Ch u w hg⟩
def TwLoc.Yt {D : D7} {Y : LatInst D} (W : TwLoc D Y) (μ : D.what₂.Tup) : LatInst D where
  vOf := Y.vOf
  Fl := Y.Fl
  Lv := fun u w hg => (W.LC μ u w hg).1
  Ch := fun u w hg => (W.LC μ u w hg).2
  Vram := Y.Vram
structure Ties9 (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (c : LatCmp D) : Prop where
  tied : ∃ hT : GatTies D, LatTied hT X Y
  vram : c.VramDef Y
  fdef : L.FDef
def Conclusion1 (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (c : LatCmp D) (Dx : DivX D)
    (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (sp : ℝ) : Prop :=
  Ties9 D L X Y c → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x, InNP X Y K c u w x → ColGe T u μ w x (totS X K Xe ce sp u w)
def ZeroGainValuation (D : D7) (L : SizeData₂ D) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) → GainZero D L (D.what₂.places.resChar w) →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Sram D u w, ColGe T u μ w x (lowS L Xe K ce sp u w)
def ColumnValuationAwayFromTypePrimes (D : D7) (L : SizeData₂ D) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Sram D u w, ColGe T u μ w x (lowS L Xe K ce sp u w)
def IntegralKernelValuation (D : D7) (Dx : DivX D) (T : TwForms D) (sp : ℝ) : Prop :=
  DGamDef D → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ D.host.d →
    D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) →
    D.what₂.places.resChar w ≠ (D.mem u).A.T → ∀ i < D.R.m,
    (∀ x ∈ ((D.fm u).lat i).L, ∃ y, (D.fm u).emb (i + 1) y = (D.mem u).C.K i ((D.fm u).emb i x) ∧
      VGe D w ((D.fm u).lat (i + 1)).L y (-((if i = 0 then 1 - sp else 1) * vDG D u w))) ∧
    ∀ μ, DV.Used D μ → μ ≠ D.what₂.mu0 → D.what₂.places.resChar w ∉ Dx.Qp μ →
      ∀ x ∈ ((T.fm u μ).lat i).L, ∃ y, (T.fm u μ).emb (i + 1) y = (D.chTw u μ).K i ((T.fm u μ).emb i x) ∧
        VGe D w ((T.fm u μ).lat (i + 1)).L y (-((if i = 0 then 1 - sp else 1) * vDG D u w))
def KindA (D : D7) (L : SizeData₂ D) : Prop :=
  ∀ j ∈ SizeData₂.lifts D, ∀ t : HH D, wPl D j (false, t) ≤ if t ∈ D.host.TT then 2 * L.sc.b' else 2 * L.sc.w'' D.R.n
def ErrorFirstTermSize (D : D7) (L : SizeData₂ D) (C : ℝ) : Prop :=
  Formalism.MainNotions.SizesAt L → KindA D L → ∀ j ∈ SizeData₂.lifts D,
    (∀ p : ℕ, p.Prime → IsResidueClassZero D p → hP D p ≠ 0 →
      max 0 (FkindA D j p) ≤
        2 * (D.R.k : ℝ) / p * (2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n) ∧
      2 * (D.R.k : ℝ) / p * (2 * (D.host.TT.card : ℝ) * L.sc.b' + 2 * (D.R.n : ℝ) * L.sc.w'' D.R.n) ≤
        8 * (D.R.k : ℝ) * D.R.n * L.sc.b' / p) ∧
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ IsResidueClassZero D p ∧ hP D p ≠ 0 ∧ (p : ℝ) ≤ L.sc.X'' D.R.n) →
      ∑ p ∈ S, Real.log p * max 0 (FkindA D j p) ≤
        C * (D.R.k : ℝ) * D.R.f * L.sc.b' * Real.log (L.sc.X'' D.R.n)
def LatticeGrowthAtPlace (X : Inst D L) (Y' : LatInst D) (K : Consts) (low : ℝ) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) : Prop :=
  ∀ F ∈ NP X Y' K u w hg,
    Y'.vKge u w hg F ((∑ j ∈ SizeData₂.lifts D, gainP X K (aL L) (bL L) (D.what₂.places.resChar w) j) + low)
def BaseChangeDefiniteGood (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) : Prop :=
  ∀ hT : GatTies D, LatTied hT X Y → ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)), LatticeGrowthAtPlace X Y K (lowFE L u w) u w hg
def TupleLatticeValuation (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (Dx : DivX D) (W : TwLoc D Y)
    (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (sp : ℝ) : Prop :=
  ErrDefs D L Xe lev K ce → ∀ μ, DV.Used D μ → ∀ (hT : GatTies D), LatTied hT X (W.Yt μ) → ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)), D.what₂.places.resChar w ∉ Dx.Qp μ →
    LatticeGrowthAtPlace X (W.Yt μ) K (lowS L Xe K ce sp u w) u w hg
def ThinScalesBoundExists (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) : Prop := Formalism.MainNotions.AuxBlock8.UnitBoundDifferenceTerm D L X Y K
def Conclusion2 (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) : Prop := Formalism.MainNotions.FormalGroupSystem.LemmaVVolumeGeneral D L X Y K
def CmpV (c : LatCmp D) (Dx : DivX D) (T : TwForms D) {Y : LatInst D} (W : TwLoc D Y) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) μ,
    DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ →
    ∀ (x : ((D.fm u).lat 0).V) (s : ℝ), (W.Yt μ).vKge u w hg (c.cmp u w hg x) s → ColGe T u μ w x s
def UAt (X : Inst D L) (Y' : LatInst D) (K : Consts) (low : ℝ) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) : Prop :=
  ∀ VVs VV' : Finset (HH D), VVs ⊆ reps X (D.what₂.places.resChar w) → VV' ⊆ VVs → ∀ F ∈ (D.gat u w hg).M,
    Y'.vKge u w hg (yProd Y' u w hg VV' F) ((∑ j ∈ SizeData₂.lifts D,
        ((∑ t0 ∈ VV', max (gU X K (aL L) (bL L) (D.what₂.places.resChar w) j t0 -
              Pr X K (bL L) (D.what₂.places.resChar w) j t0)
            (max (g0 X K (aL L) (bL L) (D.what₂.places.resChar w) j t0) 0)) +
          (∑ t0 ∈ VVs \ VV', max (g0 X K (aL L) (bL L) (D.what₂.places.resChar w) j t0) 0) +
          ∑ t0 ∈ reps X (D.what₂.places.resChar w) \ VVs,
            max (g0 X K (aL L) (bL L) (D.what₂.places.resChar w) j t0) 0)) + low)
def unitBoundAtTwistedPlaces (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (Dx : DivX D) (W : TwLoc D Y)
    (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (sp : ℝ) : Prop :=
  ErrDefs D L Xe lev K ce → ∀ μ, DV.Used D μ → ∀ (hT : GatTies D), LatTied hT X (W.Yt μ) → ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)), D.what₂.places.resChar w ∉ Dx.Qp μ →
    UAt X (W.Yt μ) K (lowS L Xe K ce sp u w) u w hg
def SysAt (D : D7) (Y' : LatInst D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) [Fact (D.what₂.places.resChar w).Prime]
    (Xs : Formalism.MainNotions.FormalGroupSystem.Sys (D.what₂.places.resChar w)) : Prop :=
  ∃ std vp unif eO eO_spec dG dG_spec om,
    Xs = Formalism.MainNotions.FormalGroupSystem.Sys.mk (D.gat u w hg) (Y'.Fl u w hg) (Y'.Lv u w hg) (Y'.Ch u w hg) std vp unif eO eO_spec dG
      dG_spec om
def SmallInertPrimeSmallOrderLengthBound (D : D7) {Y : LatInst D} (W : TwLoc D Y) : Prop :=
  ∀ (μ : D.what₂.Tup), DV.Used D μ → ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    ∀ (Xs : Formalism.MainNotions.FormalGroupSystem.Sys (D.what₂.places.resChar w)) (Ys : Formalism.MainNotions.FormalGroupSystem.Pend Xs), SysAt D (W.Yt μ) u w hg Xs →
      Formalism.MainNotions.FormalGroupSystem.admitted D Xs Ys → Formalism.MainNotions.FormalGroupSystem.LowTermBound D Xs Ys
def IsotypicPartsInternalDirectSum (D : D7) (Dx : DivX D) (T : TwForms D) (sp : ℝ) : Prop := IntegralKernelValuation D Dx T sp
def OrbitsWithoutOperator (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC)
    (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    ((IsResidueClassZero D (D.what₂.places.resChar w) ∧ hP D (D.what₂.places.resChar w) ≠ 0) ∨ IsSg D (D.what₂.places.resChar w)) →
    ¬ Exc D (D.what₂.places.resChar w) → (D.what₂.places.resChar w : ℝ) ≤ L.sc.X'' D.R.n →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Sram D u w,
      ColGe T u μ w x ((∑ j ∈ SizeData₂.lifts D, g0S X K (D.what₂.places.resChar w) j) + lowS L Xe K ce sp u w)
def MediumInertPrimeLengthBound (D : D7) (L : SizeData₂ D) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    IsResidueClassZero D (D.what₂.places.resChar w) → hP D (D.what₂.places.resChar w) = 0 → ¬ Exc D (D.what₂.places.resChar w) →
    (D.what₂.places.resChar w : ℝ) ≤ L.sc.X'' D.R.n →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Sram D u w,
      ColGe T u μ w x ((∑ j ∈ SizeData₂.lifts D, (L.F j w - EatC L ce j (D.what₂.places.resChar w) - vDG D u w)) + sp * vDG D u w)
def LossAtDiscriminant (D : D7) (L : SizeData₂ D) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    D.host.cls (D.what₂.places.resChar w) = PrimeClass.ramD →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Sram D u w,
      ColGe T u μ w x ((∑ j ∈ SizeData₂.lifts D, (L.F j w - EatD D j - vDG D u w)) + sp * vDG D u w)
def TypePrimeSizeConds (D : D7) (L : SizeData₂ D) (K : Consts) (ce : ErrC) (C : ℝ) : Prop :=
  (∀ j ∈ SizeData₂.lifts D, ∀ u : D.what₂.Word, ∑ t : HH D, ctD D u j t ≤
    2 * (D.host.TT.card : ℝ) * L.sc.b + 2 * (D.R.f : ℝ) * D.R.k * L.sc.b') ∧
  FactDGam D C ∧
  (∀ j ∈ SizeData₂.lifts D, ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ (IsResidueClassZero D p ∨ IsSg D p) ∧ ¬ (IsResidueClassZero D p ∧ hP D p = 0) ∧ (p : ℝ) ≤ L.sc.X'' D.R.n) →
    ∑ p ∈ S, Real.log p * (EatI L K ce j p - max 0 (FkindA D j p)) ≤
      C * (D.R.f : ℝ) * L.sc.b * Real.log (L.sc.X'' D.R.n))
def admitted (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (Dx : DivX D) (T : TwForms D)
    (W : TwLoc D Y) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (sp : ℝ) : Prop :=
  unitBoundAtTwistedPlaces D L X Y K Dx W lev Xe ce sp ∧ SmallInertPrimeSmallOrderLengthBound D W ∧ IsotypicPartsInternalDirectSum D Dx T sp ∧ OrbitsWithoutOperator D L X K Dx T lev Xe ce sp ∧
    MediumInertPrimeLengthBound D L K Dx T lev Xe ce sp ∧ LossAtDiscriminant D L K Dx T lev Xe ce sp
def Conclusion₂ (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (c : LatCmp D) (Dx : DivX D)
    (T : TwForms D) (W : TwLoc D Y) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (sp : ℝ) : Prop :=
  Conclusion1 D L X Y K c Dx T lev Xe ce sp ∧ ZeroGainValuation D L K Dx T lev Xe ce sp ∧ ColumnValuationAwayFromTypePrimes D L K Dx T lev Xe ce sp ∧
    TupleLatticeValuation D L X Y K Dx W lev Xe ce sp
def Stmt (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (c : LatCmp D) (Dx : DivX D) : Prop :=
  ∀ (T : TwForms D) (W : TwLoc D Y) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC), CmpV c Dx T W → ∀ sp ∈ ({0, 1} : Set ℝ),
    admitted D L X Y K Dx T W lev Xe ce sp → Conclusion₂ D L X Y K c Dx T W lev Xe ce sp
def ClosedFormOfAdmitted (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (c : LatCmp D) (Dx : DivX D) : Prop :=
  Stmt D L X Y K c Dx ∧ ∃ C : ℝ, 0 ≤ C ∧ ErrorFirstTermSize D L C
def Serv (D : D7) (L : SizeData₂ D) (X : Inst D L) (Y : LatInst D) (K : Consts) (c : LatCmp D) (Dx : DivX D)
    (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC) (C : ℝ) : Prop :=
  TypePrimeSizeConds D L K ce C ∧ Conclusion1 D L X Y K c Dx T lev Xe ce 1 ∧ ColumnValuationAwayFromTypePrimes D L K Dx T lev Xe ce 1
def KudlaFamilyStatement {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    Stmt (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK (Fm.ex x hx i).cmp (Fm.X x i)
def FamilyClosedForm {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  KudlaFamilyStatement Fm ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x, ErrorFirstTermSize (Fm.D x i) (Fm.L x i) C
def ServF {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    Serv (Fm.D x i) (Fm.L x i) (Fm.Gx x i) (Fm.Gy x i) Fm.GK (Fm.ex x hx i).cmp (Fm.X x i) (Fm.ex x hx i).tw
      (Fm.ex x hx i).lev (Fm.ex x hx i).errX Fm.cX.err C
def ServClosed (𝒞 : Formalism.MainNotions.FamClass) : Prop := Formalism.MainNotions.Closed 𝒞 fun Fm _ => ServF Fm
def ClosedAbsoluteShare (𝒞 : Formalism.MainNotions.FamClass) : Prop := Formalism.MainNotions.Closed 𝒞 fun Fm _ => FamilyClosedForm Fm
section Relations
variable {X : Inst D L} {Y : LatInst D} {K : Consts} {c : LatCmp D} {Dx : DivX D} {T : TwForms D}
  {lev : LevelData D} {Xe : ErrX D} {ce : ErrC} {sp : ℝ}
end Relations
def PairInt (D : D7) (Dx : DivX D) (T : TwForms D) : Prop :=
  DGamDef D → (∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    ∀ z ∈ locW D.what₂.places w ((D.fm u).lat D.R.m).L,
    ∀ F ∈ (D.what₂.Mtilde D.what₂.mu0).carrier, F ∈ D.what₂.V0 D.what₂.mu0 →
      ∃ y : D.what₂.LL, D.what₂.embLL y = (D.mem u).P.Ptil ((D.fm u).emb D.R.m z) ((D.eMt u).symm F) ∧
        (y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ))) ∧
  ∀ u μ, DV.Used D μ → μ ≠ D.what₂.mu0 → ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w ≠ (D.mem u).A.T →
    D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ z ∈ locW D.what₂.places w ((T.fm u μ).lat D.R.m).L,
    ∀ F ∈ (D.what₂.Mtilde μ).carrier, F ∈ D.what₂.V0 μ →
      ∃ y : D.what₂.LL, D.what₂.embLL y = (D.PTw u μ).Ptil ((T.fm u μ).emb D.R.m z) ((D.eMtTw u μ).symm F) ∧
        (y = 0 ∨ -ur D w (vDG D u w) ≤ (vAdd (D.plEq w) y : ℝ))
end Formalism.MainNotions.WeilJacquetShalikaLaw
end


