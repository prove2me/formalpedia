-- Prove2me | Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:22:11.430865+00:00
-- url     : https://prove2.me/theorems/d1131fda-3185-5a95-915b-7e0f101bc7ee
-- title:
--   Loop Tie Of
-- statement:
--   Definitions and structural lemmas for Loop Tie Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_be.hex_20.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_degRow
import Theorems.hex_6a.hex_69.Thm_Formalism_MainNotions_LocalModelPeriodLattices_deg_eq
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Pins
variable {D : D7} {X : HidaSetting D}
def ampL {Y : Full X} {u u' : D.what₂.Word} (s : TT Y u u') : ℝ :=
  ‖Formalism.L2.SG.PackageTie.hsEmb (Formalism.L2.SG.TermOp.ampN (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') s)‖
def rowL {Y : Full X} {u u' : D.what₂.Word} (s : TT Y u u') :=
  Formalism.L2.SG.TermOp.rowOf Y.TR (Y.cs u) (Y.cs u') s
variable (Y : Full X)
def AmpFibreConst : Prop :=
  ∀ (u u' : D.what₂.Word) (t : RT Y u u') (s s' : fib Y t), ampL s.1 = ampL s'.1
def FibreCount : Prop :=
  ∀ (u u' : D.what₂.Word) (t₁ t₂ : RT Y u u') (S : Finset (TT Y u u' × TT Y u u')),
    (∀ x ∈ S, x.1.toTerm = t₁ ∧ x.2.toTerm = t₂ ∧ rowL x.1 = rowL x.2) →
      ∑ x ∈ S, wRow D (X.Fu u') x.1.lam' ≤ 1
def GamPin : Prop := ∀ u u' : D.what₂.Word, (Y.tO u u').Gam1 = gaG D
variable {Y} (hF : FinX Y) (hI : SIso D.s (sOf hF))
def JtPin (T : TermTie D) : Prop :=
  ∀ (u u' : D.what₂.Word) (t : D.s.Term u u') (s : TT Y u u'), s.toTerm = hI.eT u u' t →
    hsNormSq (T.Jt t) = ampL s ^ 2
def WRowPin (T : TermTie D) : Prop :=
  ∀ (u u' : D.what₂.Word) (p : D.s.Pair u u') (s : TT Y u u'), s.toTerm = hI.eT u u' (D.s.pfst p) →
    T.wRow p = wRow D (X.Fu u) s.lam
end Pins
section Cmp
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
def pairOf {u u' : D.what₂.Word} (x : TT Y u u' × TT Y u u') (h : rowL x.1 = rowL x.2) : RP Y u u' :=
  ⟨(x.1.toTerm, x.2.toTerm), ⟨x.1, rfl⟩, ⟨x.2, rfl⟩, h⟩
def recP {u u' : D.what₂.Word} (x : TT Y u u' × TT Y u u') (h : rowL x.1 = rowL x.2) : D.s.Pair u u' :=
  (hI.eP u u').symm (pairOf x h)
end Cmp
section Classes
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
end Classes
section Cut
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
end Cut
section Fam
structure ConcAt (D : D7) (T : TermTie D) where
  X : HidaSetting D
  Y : Full X
  hF : FinX Y
  hI : SIso D.s (sOf hF)
  jt : JtPin hF hI T
  wr : WRowPin hF hI T
  fc : FibreCount Y
  gam : GamPin Y
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Yt : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (At x hx i) u u' C1)
  (Cc : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ConcAt (Fm.D x i) (At x hx i))
def RowLoopsF : Prop :=
  ∀ Cg cb Cu cT CT C0 A : ℝ, ∃ C₀ : ℝ, ∀ C ≥ C₀, OwnEv Fm fun C' Cl x i => ∀ (hx : Fm.x1 < x) u u',
    Cnt.Hyp (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cu cT CT C0 A →
      (∀ s, 2 ≤ s → s ≤ (Fm.D x i).R.k →
        ((Cc x hx i).Y.tO u u').Gam1 *
            Formalism.L2.SG.RowsOther.ampSum ((Cc x hx i).Y.tO u u') (LoopsCut.bigS ((Cc x hx i).Y.tO u u') s) ≤
          ((Fm.D x i).duS u : ℝ) *
            (LatticeSumBounds.ndRow C (Fm.D x i).R.k (Fm.D x i).R.m (Fm.D x i).R.f s (Fm.L x i).sc.b (gg (Fm.D x i))
                             (Fm.D x i).host.v (GamS (Fm.D x i) (Fm.L x i)) (Formalism.MainNotions.BridgeLemma.XiB (Fm.D x i) (Fm.L x i) u C) *
                             Formalism.MainNotions.BridgeLemma.rDD (Fm.D x i) u' +
              LatticeSumBounds.degRow C (Fm.D x i).R.k (Fm.D x i).R.m (Fm.D x i).R.f s (Fm.L x i).sc.b (gg (Fm.D x i))
                (Fm.D x i).host.v (GamS (Fm.D x i) (Fm.L x i)) (Formalism.MainNotions.BridgeLemma.XiB (Fm.D x i) (Fm.L x i) u C))) ∧
      ((Cc x hx i).Y.tO u u').Gam1 *
          Formalism.L2.SG.RowsOther.ampSum ((Cc x hx i).Y.tO u u')
            (((Cc x hx i).Y.tO u u').nsc ((Cc x hx i).Y.tO u u').genSet) ≤
        ((Fm.D x i).duS u : ℝ) *
          (Formalism.MainNotions.BridgeLemma.oneB (Fm.D x i) (Fm.L x i) C * Formalism.MainNotions.BridgeLemma.rDD (Fm.D x i) u')
end Fam
section Parts
open MeasureTheory
structure LoopRowsDat (D : D7) (T : TermTie D) (u u' : D.what₂.Word) where
  F0 : FlagG (VS D) D.R.rS (Tu D u : D.host.E)
  flag_e_eq_hyperbolic : F0.e = D.sp.hypE
  formsAtZero : F0.z = D.zmOf u
  what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)
  isRows : IsRowReps D F0 what₂
  fl_eq : ∀ t : D.s.Term u u', T.fl t = lf D F0
  Lam_mem : ∀ t : D.s.Term u u', T.abelian₂ t ∈ what₂
  frame_ok : ∀ t : D.s.Term u u', FrameOK D (T.abelian₂ t) (T.fl' t)
  wRow_eq : ∀ p : D.s.Pair u u', T.wRow p = wRow D F0 (T.abelian₂ (D.s.pfst p))
  pair_inj : ∀ p q : D.s.Pair u u', T.abelian₂ (D.s.pfst p) = T.abelian₂ (D.s.pfst q) →
    (∃ n' ∈ NLam (T.abelian₂ (D.s.pfst p)) (lf D F0), ∃ n'' ∈ NLam (T.abelian₂ (D.s.pfst p)) (lf D F0),
      FrameEqv D n' (T.fl' (D.s.pfst p)) (T.fl' (D.s.pfst q)) ∧
      FrameEqv D n'' (T.fl' (D.s.psnd p)) (T.fl' (D.s.psnd q)) ∧
      ∀ x ∈ orth (hS D) (Xsp (T.fl' (D.s.pfst q))),
        T.beta q x - n'' (T.beta p (n'.symm x)) ∈ Xsp (T.fl' (D.s.psnd q))) → p = q
structure LoopLocDat (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C1 : ℝ) : Type 1 where
  θ : ℝ
  θ_win : normWin D large₂ C1 θ
  W : D.what₂.Tau → LocW D.R.k D.R.rS
  goodW : ∀ τ, GoodW D τ u u' θ (W τ)
  A : ∀ τ, LocS (W τ)
  goodS : ∀ τ, GoodS D (lamD D τ) (A τ)
  deg_eq : ∀ τ, (A τ).deg = D.dsig τ
structure LoopTermDat (D : D7) (large₂ : SizeData₂ D) (T : TermTie D) (u u' : D.what₂.Word) (C1 : ℝ)
    (B : LoopLocDat D large₂ u u' C1) : Type 1 where
  γ : D.s.Term u u' → D.what₂.Tau → MatKR D.R.k D.R.rS
  pt : D.s.Term u u' → D.what₂.Tau → Point ℂ (D.R.rS + 1)
  θR : D.s.Term u u' → D.what₂.Tau → ℝ
  νR : D.s.Term u u' → D.what₂.Tau → Measure (Formalism.QuantumDeterminants.Mt D.R.k D.R.rS)
  volR : D.s.Term u u' → ℝ
  volR_pos : ∀ t, 0 < volR t
  gram : ∀ (t : D.s.Term u u') τ a b, Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS (B.W τ).z (B.W τ).z' (γ t τ) a b =
    ((rhoF D a * rhoF D b : ℝ) : ℂ) * embS D τ (ZhatL (T.fl t) (T.fl' t) a b)
  rel : ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → D.s.relevant t → ∀ τ,
    RelPt D (B.W τ).z (B.W τ).z' (γ t τ) (pt t τ) ∧ normWin D large₂ C1 (θR t τ) ∧
      RMeas D (B.W τ) (γ t τ) (θR t τ) (νR t τ)
  J_irr : ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → ¬ D.s.relevant t → T.Jt t = 0
  J_norm : ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → D.s.relevant t →
    hsNormSq (T.Jt t) = volR t ^ 2 * ∏ τ, hsNormSq ((B.A τ).J (νR t τ) (γ t τ))
def loopTieOfParts {D : D7} {large₂ : SizeData₂ D} {T : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ}
    (R : LoopRowsDat D T u u') (B : LoopLocDat D large₂ u u' C1) (M : LoopTermDat D large₂ T u u' C1 B) :
    LoopTie D large₂ T u u' C1 where
  F0 := R.F0
  flag_e_eq_hyperbolic := R.flag_e_eq_hyperbolic
  formsAtZero := R.formsAtZero
  what₂ := R.what₂
  isRows := R.isRows
  fl_eq := R.fl_eq
  Lam_mem := R.Lam_mem
  frame_ok := R.frame_ok
  wRow_eq := R.wRow_eq
  pair_inj := R.pair_inj
  θ := B.θ
  θ_win := B.θ_win
  W := B.W
  goodW := B.goodW
  A := B.A
  goodS := B.goodS
  deg_eq := B.deg_eq
  γ := M.γ
  pt := M.pt
  θR := M.θR
  νR := M.νR
  volR := M.volR
  volR_pos := M.volR_pos
  gram := M.gram
  rel := M.rel
  J_irr := M.J_irr
  J_norm := M.J_norm
variable {D : D7} {X : HidaSetting D} {Y : Full X}
def VolRPin (hF : FinX Y) (hI : SIso D.s (sOf hF)) {large₂ : SizeData₂ D} {T : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ}
    {B : LoopLocDat D large₂ u u' C1} (M : LoopTermDat D large₂ T u u' C1 B) : Prop :=
  ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → D.s.relevant t → D.s.generic t →
    ∃ (w : Point D.host.E (D.R.rS + 1)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (L U : Formalism.L2.SG.PairVal.MatR D),
      Formalism.L2.SG.PairVal.NormRep (hI.eT u u' t) w F' L U ∧
      M.volR t = Formalism.L2.SG.PairVal.volIdx D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M (hI.eT u u' t) w F' L
def VolRBound {large₂ : SizeData₂ D} {T : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} {B : LoopLocDat D large₂ u u' C1}
    (M : LoopTermDat D large₂ T u u' C1 B) : Prop :=
  ∀ Cg cb Cu cT CT C0 A : ℝ, ∃ Cf : ℝ → ℝ, ∀ C' Cl : ℝ, Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A →
    ∀ t : D.s.Term u u', D.s.Gterm t ≠ 0 → D.s.relevant t →
      M.volR t ≤ HHZ D large₂.sc.b (Cf Cl) (ZhatL (T.fl t) (T.fl' t)) ^ (Cf Cl * (D.R.rS : ℝ) ^ 2)
end Parts
end Formalism.L2.SG.LoopTieOf


