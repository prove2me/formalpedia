-- Prove2me | Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:36:28.549158+00:00
-- url     : https://prove2.me/theorems/c5a06feb-6806-5fdc-ab02-0574438ab1a8
-- title:
--   NGLoc Model
-- statement:
--   Definitions and structural lemmas for NGLoc Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGLocModel.lean

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.TermLoc
namespace Formalism.L2.SG.NGLocModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
open Formalism.MainNotions.S.LocNG Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
end Gen
section Fam
variable {D : D7}
structure LocFam (Z : LocDat D) (Cl Nu : Type) where
  P : Finset (PlF D)
  Om : Finset {p // p ∈ P}
  FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS
  R : ∀ p : PlF D, LocNG.Reps (FP p)
  d0 : ∀ p : PlF D, LocNG.Datum (FP p)
  Ds : ∀ p : PlF D, Finset (LocNG.Datum (FP p))
  ngenL : PlF D → ℝ
  V0 : ℝ
  rw : Cl → ℝ
  dat : Cl → Nu → Option (∀ p : {p // p ∈ P}, {d // d ∈ Ds p.1})
def LocFam.toL {Z : LocDat D} {Cl Nu : Type} (Fm : LocFam Z Cl Nu) : PN.LocalNG Cl Nu where
  P := {p // p ∈ Fm.P}
  Om := Fm.Om
  D p := {d // d ∈ Fm.Ds p.1}
  wt p d := LocNG.Datum.wt (Fm.d0 p.1) d.1
  aN p d := LocNG.amp (Fm.R p.1) d.1 (LocNG.BBne (H := locH Z p.1))
  aZ p d := LocNG.amp (Fm.R p.1) d.1 (fun t => ¬ LocNG.BBne (H := locH Z p.1) t)
  H p := (Fm.FP p.1).Hp
  nn p := (LocNG.nn (Fm.R p.1) (Fm.d0 p.1)).toReal
  ngen p := Fm.ngenL p.1
  q p := LocNG.qF (D.s.atP p.1).Fp
  V0 := Fm.V0
  rw := Fm.rw
  dat := Fm.dat
def FamOK {Z : LocDat D} {τ : Type} {Cl Nu : Type}
    (N : PN.NGData τ D.host.E D.R.rS Cl Nu) (γ : PN.Pts D.host.E D.R.rS) (S : Finset (Cl × Nu)) (C0n : ℕ) (AAre : ℝ)
    (Fm : LocFam Z Cl Nu) : Prop :=
  (∀ p ∈ Fm.P, (Fm.FP p).RelG (LocNG.theta (Z.M p))) ∧
  (∀ p ∈ Fm.P, ∃ (d : LocNG.Datum (Fm.FP p)) (t : Formalism.MainNotions.S.Loc.Term (Vp D p) (Z.M p) D.R.rS),
    LocNG.IsTermOver (Fm.FP p) d t) ∧
  (∀ p : {p // p ∈ Fm.P}, p ∈ Fm.Om ↔ ¬ (Fm.FP p.1).PrimeTo) ∧
  (∀ p ∈ Fm.P, ∀ d ∈ Fm.Ds p, d ∈ (Fm.R p).RD) ∧ (∀ p ∈ Fm.P, LocNG.nn (Fm.R p) (Fm.d0 p) ≠ ⊤) ∧
  0 ≤ Fm.V0 ∧ (∀ c, 0 ≤ Fm.rw c) ∧ Fm.toL.MassRatioAt C0n D.R.rS ∧ Fm.toL.Unfold ∧
  (∀ x ∈ S, N.a2 x.1 γ x.2 = Fm.toL.a2 x.1 x.2) ∧ N.Hh γ = Fm.toL.Htot ∧
  0 < Fm.toL.ngenTot ∧ Fm.toL.ngenTot ≤ AAre * 2 * N.Hh γ ^ PN.eN D.R.rS * N.n γ
def a2W {Cl Nu : Type} (L : PN.LocalNG Cl Nu) (amp : (∀ p, L.D p) → ℂ) (c : Cl) (ν : Nu) : ℝ :=
  match L.dat c ν with
  | none => 0
  | some d => L.rw c * ‖amp d‖ ^ 2
def FamOKS {Z : LocDat D} {τ : Type} {Cl Nu : Type}
    (N : PN.NGData τ D.host.E D.R.rS Cl Nu) (γ : PN.Pts D.host.E D.R.rS) (S : Finset (Cl × Nu)) (C0n : ℕ) (AAre : ℝ)
    (amp : ∀ L : PN.LocalNG Cl Nu, (∀ p, L.D p) → ℂ) (Fm : LocFam Z Cl Nu) : Prop :=
  (∀ p ∈ Fm.P, (Fm.FP p).RelG (LocNG.theta (Z.M p))) ∧
  (∀ p ∈ Fm.P, ∃ (d : LocNG.Datum (Fm.FP p)) (t : Formalism.MainNotions.S.Loc.Term (Vp D p) (Z.M p) D.R.rS),
    LocNG.IsTermOver (Fm.FP p) d t) ∧
  (∀ p : {p // p ∈ Fm.P}, p ∈ Fm.Om ↔ ¬ (Fm.FP p.1).PrimeTo) ∧
  (∀ p ∈ Fm.P, ∀ d ∈ Fm.Ds p, d ∈ (Fm.R p).RD) ∧ (∀ p ∈ Fm.P, LocNG.nn (Fm.R p) (Fm.d0 p) ≠ ⊤) ∧
  0 ≤ Fm.V0 ∧ (∀ c, 0 ≤ Fm.rw c) ∧ Fm.toL.MassRatioAt C0n D.R.rS ∧ Fm.toL.Unfold ∧
  (∀ x ∈ S, N.a2 x.1 γ x.2 = a2W Fm.toL (amp Fm.toL) x.1 x.2) ∧ N.Hh γ = Fm.toL.Htot ∧
  0 < Fm.toL.ngenTot ∧ Fm.toL.ngenTot ≤ AAre * 2 * N.Hh γ ^ PN.eN D.R.rS * N.n γ
end Fam
section Step
def zOf {D : D7} {X : HidaSetting D} (Y : Full X) : LocDat D := ⟨Y.δ, Y.M, Y.agree⟩
def StepFamC : Prop :=
  ∀ Cg cb Cw cT CT C0 : ℝ, ∃ C0n : ℕ, ∃ CSt : ℝ, 0 ≤ CSt ∧ ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
      Ctx Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' →
      ∀ (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
        (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ), MassDataTie X hb X0 ψ →
      ∀ (sd C Th : ℝ) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
        (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
        (vR : Formalism.L2.SG.TermDef.Term D u u' F0 what₂ → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' F0 what₂)
        (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (Irat Ire : ℝ),
        MassDataAdmissible X Y u u' (bkU X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq) Irat Ire →
      ∀ ν, Pinned X u u' ν →
      ∃ s : X.B.I.Ginf → NNReal,
        (∀ γ, Formalism.L2.SG.RealObj.RegX X u u' γ → s γ = 1) ∧ (∀ γ, 0 < s γ) ∧
        (∀ γ, (s γ : ℝ) ^ 2 ≤ large₂.sc.b ^ (CSt * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 3 * D.R.f)) ∧
        ∀ γ, PN.IsPt (Y.tO u u') (NOf2 Y u u' (sc s ν) ν (fun _ => 0)) γ →
          ∀ S : Finset (Set (TauC Y u u') × NuC D), ∃ Fm : LocFam (zOf Y) (Set (TauC Y u u')) (NuC D),
            FamOK (NOf2 Y u u' (sc s ν) ν (fun _ => 0)) γ S C0n
              (PN.abelian₂ (2 * D.host.v) D.R.rS D.R.k D.R.f * (bkU X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq).AA) Fm
end Step
end Formalism.L2.SG.NGLocModel


