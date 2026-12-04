-- Prove2me | Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:08.700077+00:00
-- url     : https://prove2.me/theorems/6b24543e-aeba-5c7f-8e2f-04ca470a7153
-- title:
--   Main Eq Cut
-- statement:
--   Definitions and structural lemmas for Main Eq Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/MainEqCut.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_e6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentBlockMeasure
import Definitions.hex_4b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictK
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b2.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfA
import Definitions.hex_70.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramLocPfB
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_fe.hex_b5.Thm_Formalism_L2_SG_Pf_WFL_CayPair_PB
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
namespace Formalism.L2.SG.Pf.MainEqCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Abs
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
def genT (X : PB.Terms τ Rw I H H₁) : PB.Terms τ Rw I H H₁ :=
  { X with
    gener := fun t => ¬ X.gener t
    s0 := fun t t' => if X.s0 t t' = 1 ∧ X.scal t t' then 1 else 2 }
variable {Cl Nu : Type}
def ampGen (L : PN.LocalNG Cl Nu) (d : ∀ p, L.D p) : ℂ := ∏ p, L.aZ p (d p)
def weightedGenericAmplitudeSq (L : PN.LocalNG Cl Nu) (c : Cl) (ν : Nu) : ℝ :=
  match L.dat c ν with
  | none => 0
  | some d => L.rw c * ‖ampGen L d‖ ^ 2
def ZAt (L : PN.LocalNG Cl Nu) (C1 r : ℕ) : Prop :=
  ∀ p, ∑ d, L.wt p d * ‖L.aZ p d‖ ^ 2 ≤ L.H p ^ (C1 * (r + 1) ^ 2) * L.nn p
def MeanAmpGen : Prop :=
  ∀ (Cl Nu : Type) (L : PN.LocalNG Cl Nu) (C1 C0 r : ℕ), L.Basic → ZAt L C1 r → L.MassRatioAt C0 r → L.Unfold →
    ∀ S : Finset (Cl × Nu), ∑ x ∈ S, weightedGenericAmplitudeSq L x.1 x.2 ≤ L.Htot ^ PN.e7 C1 C0 r * L.ngenTot
def LocalInputG {E : Type} [Field E] {r : ℕ} (X : PB.Terms τ Rw I H H₁) (N : PN.NGData τ E r Cl Nu) (C1 C0 : ℕ) :
    Prop :=
  ∀ γ, PN.IsPt X N γ → ∀ S : Finset (Cl × Nu), ∃ L : PN.LocalNG Cl Nu, L.Basic ∧ ZAt L C1 r ∧ L.MassRatioAt C0 r ∧
    L.Unfold ∧ (∀ x ∈ S, N.a2 x.1 γ x.2 = weightedGenericAmplitudeSq L x.1 x.2) ∧ N.Hh γ = L.Htot ∧ N.ngen γ = L.ngenTot
def GenInputs {E : Type} [Field E] [NumberField E] {r : ℕ} (X : PB.Terms τ Rw I H H₁) (N : PN.NGData τ E r Cl Nu)
    (f C1 C0 A : ℕ) (CB b rd g TT cSt AAre e1 Ire : ℝ) : Prop :=
  PN.ClassInput (genT X) N ∧ PN.AmpInput (genT X) N ∧
  PN.NormalsInput (genT X) N (rd ^ (12 * r * (r + 1) * f) * TT ^ (6 * f)) ∧
  PN.PointsInput (genT X) N ∧ LocalInputG (genT X) N C1 C0 ∧ PN.MeasureInput (genT X) N cSt ∧
  PN.GenMassInput (genT X) N AAre e1 ∧ PN.HeightInput (genT X) N (g ^ f) ∧
  PN.PointSumInput (genT X) N (A * (r + 1) ^ 2)
    (Real.exp (CB * ((2 * r + 2 : ℕ) : ℝ) ^ 5 * f * Real.log b) * Ire)
end Abs
def RowGenAbstract : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (τ Rw I H H₁ : Type) [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] (X : PB.Terms τ Rw I H H₁) (r : ℕ) (Cl Nu : Type) (N : PN.NGData τ E r Cl Nu)
    (C1 C0 Aexp : ℕ) (Pc gf cSt AAre e1 TB : ℝ),
    PN.e7 C1 C0 r + PN.eN r + 6 ≤ Aexp → 0 < Pc → 1 ≤ gf → 0 ≤ cSt → 0 ≤ AAre → 0 ≤ e1 →
    X.AbsConv → PN.ClassInput (genT X) N → PN.AmpInput (genT X) N → PN.NormalsInput (genT X) N Pc →
    PN.PointsInput (genT X) N → LocalInputG (genT X) N C1 C0 → PN.MeasureInput (genT X) N cSt →
    PN.GenMassInput (genT X) N AAre e1 → PN.HeightInput (genT X) N gf → PN.PointSumInput (genT X) N Aexp TB →
    X.pairSum (X.sc X.genSet) ≤ X.Gam1 * (64 ^ (Fintype.card (InfinitePlace E) * (r + 1)) *
      (cSt * AAre * e1 * Pc * gf ^ Aexp * TB))
def RowGenJoint : Prop :=
  ∀ (C1 C0 A : ℕ) (CB CSt Cg CT : ℝ), 0 ≤ CB → 0 ≤ CSt → 0 ≤ Cg → 0 ≤ CT →
    C1 + C0 + 38 ≤ A → ∃ Cn : ℝ, 0 ≤ Cn ∧
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (τ Rw I H H₁ : Type) [Fintype I]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
      [CompleteSpace H₁] (X : PB.Terms τ Rw I H H₁) (r k : ℕ) (Cl Nu : Type) (N : PN.NGData τ E r Cl Nu)
      (P : Type) [Fintype P] (B : S3.MassData P) (b rd g TT cSt e1 Irat Ire : ℝ),
      X.AbsConv → X.Gam1 = B.Gam1 → PN.NormInputs B →
      PN.FrameInputs B rd g r k (Fintype.card (InfinitePlace E)) Irat Ire →
      PN.NGSizes Cg CT CSt r (Fintype.card (InfinitePlace E)) b rd g TT cSt e1 →
      GenInputs X N (Fintype.card (InfinitePlace E)) C1 C0 A CB b rd g TT cSt
        (PN.abelian₂ rd r k (Fintype.card (InfinitePlace E)) * B.AA) e1 Ire →
      X.RowMain (Real.exp (Cn * ((2 * r + 2 : ℕ) : ℝ) ^ 5 * (Fintype.card (InfinitePlace E) : ℕ) * Real.log b))
        (B.d * B.d' / B.Dstar)
section Conc
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u : D.what₂.Word)
def clsG (t : TauC Y u u) : Set (TauC Y u u) :=
  {t' | t' ∈ (Y.tO u u).genSet ∧ (Y.tO u u).rowOf t' = (Y.tO u u).rowOf t ∧ (Y.tO u u).s0 t t' = 1 ∧
    (Y.tO u u).scal t t'}
def grpGC (c : Set (TauC Y u u)) (γ : PN.Pts D.host.E D.R.rS) (ν : NuC D) :=
  ∑' t : TauC Y u u, ((Y.tO u u).genSet ∩ {t | clsG Y u t = c ∧ ptPN t = γ ∧ nmlOf Y u u t = ν}).indicator
    (Y.tO u u).vec t
def a2GC (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (c : Set (TauC Y u u)) (γ : PN.Pts D.host.E D.R.rS) (ν : NuC D) :
    ℝ :=
  ‖grpGC Y u c γ ν‖ ^ 2 / J2of Y u u νq γ
def NOfG (νL νB : X.B.I.Ginf → Measure X.B.I.Ginf) (ng : PN.Pts D.host.E D.R.rS → ℝ) :
    PN.NGData (TauC Y u u) D.host.E D.R.rS (Set (TauC Y u u)) (NuC D) where
  cls := clsG Y u
  pt := ptPN
  nml := nmlOf Y u u
  a2 := a2GC Y u νL
  J2loc := J2of Y u u νL
  jacobianSquareBound := J2of Y u u νB
  n := nPt D.host.rdE D.R.k ((Tu D u : ℕ) * (Tu D u : ℕ))
  NG := NGPt D.host.rdE ((Tu D u : ℕ) * (Tu D u : ℕ))
  ND := NDPt D.host.rdE
  Hh := HPt D.host.rdE (X.B.g : ℝ) ((Tu D u : ℕ) * (Tu D u : ℕ))
  ngen := ng
end Conc
def GenCutC : Prop :=
  ∀ Cg cb Cw cT CT C0 A : ℝ, ∃ (C1 C0n Aexp : ℕ) (CB CSt Cgs CTs : ℝ), 0 ≤ CB ∧ 0 ≤ CSt ∧ 0 ≤ Cgs ∧ 0 ≤ CTs ∧
    C1 + C0n + 38 ≤ Aexp ∧ ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word),
      Formalism.MainNotions.S.Cnt.Hyp D large₂ u u C' Cl Cg cb Cw cT CT C0 A → ConcTie X Y →
      ∃ (P : Type) (_ : Fintype P) (B : S3.MassData P) (cSt e1 Irat Ire : ℝ)
        (νL νB : X.B.I.Ginf → Measure X.B.I.Ginf) (ng : PN.Pts D.host.E D.R.rS → ℝ),
        Formalism.L2.SG.RealObj.NuQOK X u u νL ∧ Formalism.L2.SG.RealObj.NuQOK X u u νB ∧
        (Y.tO u u).Gam1 = B.Gam1 ∧ B.d * B.d' / B.Dstar = ddC X Y u u ∧ PN.NormInputs B ∧
        PN.FrameInputs B (2 * D.host.v) (X.B.g : ℝ) D.R.rS D.R.k D.R.f Irat Ire ∧
        PN.NGSizes Cgs CTs CSt D.R.rS D.R.f large₂.sc.b (2 * D.host.v) (X.B.g : ℝ)
          (((Tu D u : ℕ) : ℝ) * ((Tu D u : ℕ) : ℝ)) cSt e1 ∧
        GenInputs (Y.tO u u) (NOfG Y u νL νB ng) D.R.f C1 C0n Aexp CB large₂.sc.b (2 * D.host.v) (X.B.g : ℝ)
          (((Tu D u : ℕ) : ℝ) * ((Tu D u : ℕ) : ℝ)) cSt (PN.abelian₂ (2 * D.host.v) D.R.rS D.R.k D.R.f * B.AA) e1 Ire
open Formalism.L2.SG.NormCut in

def DegLeftActC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), ConcTie X Y →
    OOIntAll X u u (X.Fu u) (X.Fu u) (Y.what₂ u) (Y.what₂ u) → AmpWellDef (X.Fu u) (X.Fu u) (Y.cs u) (Y.cs u) →
    OOFundIndep X u u (X.Fu u) (X.Fu u) (Y.what₂ u) (Y.what₂ u) →
    Formalism.L2.SG.Pf.SatGram.LeftAct (X.Fu u) (X.Fu u) Y.TR (Y.cs u) (Y.cs u) (Y.FN u) (Y.FN u) (Y.tO u u).degSet
      (Aset Y.TR (Y.cs u))
open Formalism.L2.SG.NormCut in

def DegRightActC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), ConcTie X Y →
    OOIntAll X u u (X.Fu u) (X.Fu u) (Y.what₂ u) (Y.what₂ u) → AmpWellDef (X.Fu u) (X.Fu u) (Y.cs u) (Y.cs u) →
    OOFundIndep X u u (X.Fu u) (X.Fu u) (Y.what₂ u) (Y.what₂ u) →
    Formalism.L2.SG.Pf.SatGram.RightAct (X.Fu u) (X.Fu u) Y.TR (Y.cs u) (Y.cs u) (Y.FN u) (Y.FN u) (Y.tO u u).degSet
      (Aset Y.TR (Y.cs u))
open Formalism.L2.SG.NormCut in

def ChiNBiC : Prop := ∀ (D : D7) (X : HidaSetting D), ChiNBi X
open Formalism.L2.SG.NormCut in

def ColFreeC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u : D.what₂.Word), ConcTie X Y →
    ColFree (X.Fu u) Y.TR (Y.cs u) (Aset Y.TR (Y.cs u)) (scOf Y.TR (Y.cs u))
def TypedCountC : Prop :=
  ∀ (D : D7) (X : HidaSetting D) (Y : Full X), ConcTie X Y → ∀ i : Fin 2,
    Fintype.card {v : Y.TR.Pl // Fintype.card (Y.TR.Fq v) = D.host.g i} = D.R.f
end Formalism.L2.SG.Pf.MainEqCut
namespace Formalism.L2.SG.Pf.MainEqCut
open Finset
end Formalism.L2.SG.Pf.MainEqCut
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqCut
end Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.MainEqCut
open Finset
variable {Cl Nu : Type}
end Formalism.L2.SG.Pf.MainEqCut
namespace Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.MainEqCut
end Formalism.L2.SG.Pf


