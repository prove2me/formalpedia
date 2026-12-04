-- Prove2me | Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:49:31.974468+00:00
-- url     : https://prove2.me/theorems/39f1a115-62d6-558f-8dd2-dab09a388b3e
-- title:
--   Fam Defs
-- statement:
--   Definitions and structural lemmas for Fam Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FamDefs.lean

import Mathlib
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel
namespace Formalism.L2.SG.FamDefs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Loc
open Formalism.MainNotions.S.LocNG Formalism.MainNotions.S.Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
def ngenLoc {P : FPair H r} (R : Reps P) (d0 : Datum P) (c1 : Set (Matrix (Fin (r + 1)) (Fin (r + 1)) E)) : ENNReal :=
  ∑' d : R.RD, ENNReal.ofReal (Datum.wt d0 d.1) *
    ∑' t : R.RT d.1, (if ¬ BBne (H := H) t.1 ∧ H.Zhat t.1.f t.1.f' ∈ c1 then ENNReal.ofReal (mu P t.1) else 0)
def LocalLowerBoundAtCoset (C0 : ℕ) (P : FPair H r) (R : Reps P) (d0 : Datum P) (c1 : Set (Matrix (Fin (r + 1)) (Fin (r + 1)) E)) :
    Prop :=
  0 < ngenLoc R d0 c1 ∧ ngenLoc R d0 c1 ≠ ⊤ ∧
  (P.PrimeTo → nn R d0 = ngenLoc R d0 c1) ∧
  nn R d0 ≤ ENNReal.ofReal (8 * P.Hp ^ (C0 * (r + 1) ^ 2 + 2 * (2 * r + 2))) * ngenLoc R d0 c1
def IntUni (M : Model F E) (A : Matrix (Fin (r + 1)) (Fin (r + 1)) E) : Prop :=
  (∀ a b, b < a → A a b = 0) ∧ (∀ a, A a a = 1) ∧ ∀ a b, A a b ∈ M.L.O
def clsLoc (M : Model F E) (Y0 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) : Set (Matrix (Fin (r + 1)) (Fin (r + 1)) E) :=
  {Y | ∃ A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E, IntUni M A ∧ IntUni M A' ∧
    (∀ a b, A a b - A' a b ∈ Submodule.span M.L.O {algebraMap F E (theta M)}) ∧
    Y = (A.transpose.map M.L.cj) * Y0 * A'}
end Loc
def LocalLowerBoundAllCosets (k r C0 : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Loc.Model F E), M.OK →
    ∀ (V : Type) [AddCommGroup V] [Module E V] (H : Loc.HermSp M V),
      Module.finrank E V = k + 2 * r + 1 →
      ∀ P : LocNG.FPair H r, P.RelG (LocNG.theta M) →
      ∀ (R : LocNG.Reps P) (d0 : LocNG.Datum P), (∃ t0 : Loc.Term V M r, LocNG.IsTermOver P d0 t0) →
      ∀ (d : LocNG.Datum P) (t : Loc.Term V M r), LocNG.IsTermOver P d t →
      ∀ Y0, H.Zhat t.f t.f' ∈ clsLoc M Y0 → LocalLowerBoundAtCoset C0 P R d0 (clsLoc M Y0)
section Glob
open Formalism.MainNotions.S.LocNG
variable {D : D7} {X : HidaSetting D} (Y : Full X) (u u' : D.what₂.Word)
def locF (p : PlF D) {T : D.host.E} (F : LFlag (VS D) D.R.rS T) : Fin (D.R.rS + 1) → Vp D p :=
  fun a => frFac (zOf Y).δ p a • baseChange₂ D p (frame F a)
abbrev locF' (p : PlF D) {T : D.host.E} (F : LFlag (VS D) D.R.rS T) : Fin (D.R.rS + 1) → Vp D p := locF Y p F
def locT (t : TauC Y u u') (p : PlF D) : Loc.Term (Vp D p) ((zOf Y).M p) D.R.rS where
  abelian₂ := lattice₂ D (zOf Y).M p t.toTerm.lam
  f a := frFac (zOf Y).δ p a • baseChange₂ D p (frame (lf D (X.Fu u)) a)
  f' b := frFac (zOf Y).δ p b • baseChange₂ D p (frameAct (frame (Quot.out t.toTerm.cls).1)
    (admXi D t.toTerm.lam (lf D (X.Fu u)) (Quot.out t.toTerm.cls).1)⁻¹ b)
  T := ((Tu D u : ℕ) : (D.s.atP p).Fp)
  T' := ((Tu D u' : ℕ) : (D.s.atP p).Fp)
variable {Y u u'}
def moveT {p : PlF D} {Mp : Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} (g : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p)
    (t : Loc.Term (Vp D p) Mp D.R.rS) : Loc.Term (Vp D p) Mp D.R.rS where
  abelian₂ := img g t.abelian₂
  f b := g (t.f b)
  f' b := g (t.f' b)
  T := t.T
  T' := t.T'
def OverOrb {Cl Nu : Type} (Fm : LocFam (zOf Y) Cl Nu) (t : TauC Y u u') (p : PlF D) (d : Datum (Fm.FP p)) : Prop :=
  ∃ g : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p, IsUnitary (locH (zOf Y) p) g ∧
    ∃ d' : Datum (Fm.FP p), Datum.Rel d d' ∧ IsTermOver (Fm.FP p) d' (moveT g (locT Y u u' t p))
def OrbitFamilyIdentityAt {Cl Nu : Type} (Fm : LocFam (zOf Y) Cl Nu) (V0 : ℝ) : Prop :=
  0 < V0 ∧ ∀ d : (∀ p : {p // p ∈ Fm.P}, {d // d ∈ Fm.Ds p.1}), (∃ x : Cl × Nu, Fm.dat x.1 x.2 = some d) →
    ∑' x : {x : Cl × Nu // Fm.dat x.1 x.2 = some d}, ENNReal.ofReal (Fm.rw x.1.1) =
      ENNReal.ofReal (V0 * ∏ p, Fm.toL.wt p (d p))
def FamTie {Cl Nu : Type} (TS : Set (TauC Y u u')) (cls : TauC Y u u' → Cl) (nml : TauC Y u u' → Nu)
    (γ : PN.Pts D.host.E D.R.rS) (Fm : LocFam (zOf Y) Cl Nu) : Prop :=
  ∃ (w : Point D.host.E (D.R.rS + 1)) (F00 : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (F'0 F'1 : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)),
    toPts w = γ ∧

    (∀ p ∈ Fm.P, ∀ d ∈ Fm.Ds p, d ∈ (Fm.R p).RD) ∧

    Fm.V0 = (if h : ∃ v, OrbitFamilyIdentityAt Fm v then h.choose else 0) ∧

    (∃ n ∈ Formalism.L2.SG.NGData.NRat (lf D (X.Fu u)), ∀ a, frame F00 a = n (frame (lf D (X.Fu u)) a)) ∧
    ZhatOM (ZhatL F00 F'0) = ptMat w ∧
    (∀ p, (Fm.FP p).A.f = locF Y p F00 ∧ (Fm.FP p).B.f = locF' Y p F'0 ∧
      (Fm.FP p).A.T = ((Tu D u : ℕ) : (D.s.atP p).Fp) ∧ (Fm.FP p).B.T = ((Tu D u' : ℕ) : (D.s.atP p).Fp)) ∧

    (∀ p : {p // p ∈ Fm.P}, p ∈ Fm.Om ↔ ¬ (Fm.FP p.1).PrimeTo) ∧ (∀ p, p ∉ Fm.P → (Fm.FP p).PrimeTo) ∧

    (∀ p, p ∉ Fm.P → ∀ t ∈ TS, ptPN t = γ → OverOrb Fm t p (Fm.d0 p)) ∧

    (∃ t₀ ∈ TS, ptPN t₀ = γ ∧ ∀ p, p ∉ Fm.P → IsTermOver (Fm.FP p) (Fm.d0 p) (locT Y u u' t₀ p)) ∧
    (∀ p ∈ Fm.P, ∃ t : Loc.Term (Vp D p) ((zOf Y).M p) D.R.rS, IsTermOver (Fm.FP p) (Fm.d0 p) t) ∧

    (∃ Λ₀ : Submodule (𝓞 D.host.E) (VS D).V, Submodule.IsLattice D.host.E Λ₀ ∧ ∀ p, p ∉ Fm.P →
      IsTermOver (Fm.FP p) (Fm.d0 p) ⟨lattice₂ D (zOf Y).M p Λ₀, locF Y p F00, locF' Y p F'0,
        ((Tu D u : ℕ) : (D.s.atP p).Fp), ((Tu D u' : ℕ) : (D.s.atP p).Fp)⟩) ∧

    (∀ c ν, match Fm.dat c ν with
      | none => ¬ ∃ t ∈ TS, cls t = c ∧ ptPN t = γ ∧ nml t = ν
      | some d => (∃ t ∈ TS, cls t = c ∧ ptPN t = γ ∧ nml t = ν) ∧
          ∀ t ∈ TS, cls t = c → ptPN t = γ → nml t = ν →
            (∀ p (hp : p ∈ Fm.P), OverOrb Fm t p (d ⟨p, hp⟩).1) ∧ Fm.rw c = (Formalism.L2.SG.TermOp.wt t) ^ 2) ∧

    (∃ L U : Formalism.L2.SG.PairVal.MatR D, Formalism.MainNotions.S.IsLoUni L ∧ Formalism.MainNotions.S.IsUpUni U ∧
      ZhatOM (ZhatL (lf D (X.Fu u)) F'1) = L * ptMat w * U) ∧
    ∀ p ∈ Fm.P, Fm.ngenL p =
        (ngenLoc (Fm.R p) (Fm.d0 p) (clsLoc ((zOf Y).M p)
          ((locH (zOf Y) p).Zhat (locF Y p (lf D (X.Fu u))) (locF' Y p F'1)))).toReal ∧
      ∃ (d : Datum (Fm.FP p)) (t : Loc.Term (Vp D p) ((zOf Y).M p) D.R.rS), IsTermOver (Fm.FP p) d t ∧
        (locH (zOf Y) p).Zhat t.f t.f' ∈ clsLoc ((zOf Y).M p)
          ((locH (zOf Y) p).Zhat (locF Y p (lf D (X.Fu u))) (locF' Y p F'1))
end Glob
section Leaves
open Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
def HTie : Prop :=
  ∀ Cg cb Cw cT CT C0 : ℝ, ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
      Ctx Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' →
      ∀ {Cl Nu : Type} (TS : Set (TauC Y u u')) (cls : TauC Y u u' → Cl) (nml : TauC Y u u' → Nu)
        (γ : PN.Pts D.host.E D.R.rS) (Fm : LocFam (zOf Y) Cl Nu),
        FamTie TS cls nml γ Fm →
          Formalism.L2.SG.RowsConc.HPt D.host.rdE (X.B.g : ℝ) ((Tu D u : ℕ) * (Tu D u' : ℕ)) γ = Fm.toL.Htot
def OrbitFamilyIdentityNonGeneric : Prop :=
  ∀ Cg cb Cw cT CT C0 : ℝ, ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
      Ctx Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' →
      ∀ (νL νB : X.B.I.Ginf → Measure X.B.I.Ginf) (ng : PN.Pts D.host.E D.R.rS → ℝ)
        (γ : PN.Pts D.host.E D.R.rS), PN.IsPt (Y.tO u u') (NOf2 Y u u' νL νB ng) γ →
      ∀ (S : Finset (Set (TauC Y u u') × NuC D)) (Fm : LocFam (zOf Y) (Set (TauC Y u u')) (NuC D)),
        FamTie (Y.tO u u').ngSet (clsOf Y u u') (nmlOf Y u u') γ Fm → ∃ V0, OrbitFamilyIdentityAt Fm V0
def WeightsNG : Prop :=
  ∀ Cg cb Cw cT CT C0 : ℝ, ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
      Ctx Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' →
      ∀ (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
        (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ), MassDataTie X hb X0 ψ →
      ∀ (sd C Th : ℝ) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
        (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
        (vR : Formalism.L2.SG.TermDef.Term D u u' F0 what₂ → ℝ) (Q : Formalism.L2.SG.PairVal.PairSys D u u' F0 what₂)
        (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (Irat Ire : ℝ),
        MassDataAdmissible X Y u u' (bkU X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq) Irat Ire →
      ∀ (νL νB : X.B.I.Ginf → Measure X.B.I.Ginf) (ng : PN.Pts D.host.E D.R.rS → ℝ)
        (γ : PN.Pts D.host.E D.R.rS), PN.IsPt (Y.tO u u') (NOf2 Y u u' νL νB ng) γ →
      ∀ (S : Finset (Set (TauC Y u u') × NuC D)) (Fm : LocFam (zOf Y) (Set (TauC Y u u')) (NuC D)),
        FamTie (Y.tO u u').ngSet (clsOf Y u u') (nmlOf Y u u') γ Fm →
        (∀ p ∈ Fm.P, (Fm.FP p).RelG (LocNG.theta ((zOf Y).M p))) →
        (∀ p ∈ Fm.P, ∃ (d : Datum (Fm.FP p)) (t : Loc.Term (Vp D p) ((zOf Y).M p) D.R.rS), IsTermOver (Fm.FP p) d t) →
        OrbitFamilyIdentityAt Fm Fm.V0 → 0 < Fm.toL.ngenTot ∧ Fm.toL.ngenTot ≤
          PN.abelian₂ (2 * D.host.v) D.R.rS D.R.k D.R.f * (bkU X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq).AA * 2 *
            (NOf2 Y u u' νL νB ng).Hh γ ^ PN.eN D.R.rS * (NOf2 Y u u' νL νB ng).n γ
def ProductStructureNonGeneric : Prop :=
  ∀ Cg cb Cw cT CT C0 : ℝ, ∃ CSt : ℝ, 0 ≤ CSt ∧ ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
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
        ∀ (S : Finset (Set (TauC Y u u') × NuC D)) (Fm : LocFam (zOf Y) (Set (TauC Y u u')) (NuC D)),
          FamTie (Y.tO u u').ngSet (clsOf Y u u') (nmlOf Y u u') γ Fm →
          ∀ x ∈ S, (NOf2 Y u u' (sc s ν) ν (fun _ => 0)).a2 x.1 γ x.2 = a2W Fm.toL Fm.toL.ampNG x.1 x.2
def ExistNG : Prop :=
  ∀ Cg cb Cw cT CT C0 : ℝ, ∃ C'₀ Cl₀ : ℝ, ∀ C' Cl : ℝ, C'₀ ≤ C' → Cl₀ ≤ Cl →
    ∀ (D : D7) (large₂ : SizeData₂ D) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
      Ctx Cg cb Cw cT CT C0 C' Cl D large₂ X Y u u' →
      ∀ (νL νB : X.B.I.Ginf → Measure X.B.I.Ginf) (ng : PN.Pts D.host.E D.R.rS → ℝ)
        (γ : PN.Pts D.host.E D.R.rS), PN.IsPt (Y.tO u u') (NOf2 Y u u' νL νB ng) γ →
      ∀ S : Finset (Set (TauC Y u u') × NuC D), ∃ Fm : LocFam (zOf Y) (Set (TauC Y u u')) (NuC D),
        FamTie (Y.tO u u').ngSet (clsOf Y u u') (nmlOf Y u u') γ Fm ∧
        (∀ p ∈ Fm.P, (Fm.FP p).RelG (LocNG.theta ((zOf Y).M p))) ∧
        (∀ p ∈ Fm.P, ∃ (d : Datum (Fm.FP p)) (t : Loc.Term (Vp D p) ((zOf Y).M p) D.R.rS), IsTermOver (Fm.FP p) d t) ∧
        (∀ p ∈ Fm.P, ∀ d ∈ Fm.Ds p, d ∈ (Fm.R p).RD) ∧ (∀ c, 0 ≤ Fm.rw c)
end Leaves
section Assembly
open Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
end Assembly
end Formalism.L2.SG.FamDefs


