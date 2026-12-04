-- Prove2me | Definitions.hex_7d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsEquivariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftsEquivariant
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T14:20:16.450154+00:00
-- url     : https://prove2.me/theorems/7dcdc746-b902-57f1-a191-085fe31df6e0
-- title:
--   Lifts Equivariant
-- statement:
--   Definitions and structural lemmas for Lifts Equivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftsEquivariant.lean

import Mathlib
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
namespace GlobalTheory.AdjBlock
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def HeckeNormal {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (J : Subgroup (GA D V)) (H : HMod (MMap M))
    {Pl0 : Type} (ok : Set Pl0) (pl : Pl0 → Pl D.host.E) : Prop :=
  ∃ T : ok × ℕ → Module.End ℂ H.H, (∀ P, T (P, 0) = 1) ∧
    (∀ (P : ok) (k : ℕ), k ≤ V.rank → ∀ α : GA D V, IsHeckeAt V (pl P) k α → ∀ B : Finset (GA D V),
      Bridge.IsDC J α⁻¹ B → ∀ x, H.e (T (P, k) x) = heckeOn M B (H.e x)) ∧
    Col.PairComm T ∧ ∀ i, Commute (T i) (LinearMap.adjoint (T i))
def IsDefEig (V : HSp D) (J : Subgroup (Bridge.Gf V)) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {Pl0 : Type} (ok : Set Pl0) (pl : Pl0 → Pl D.host.E) (q : Pl0 → ℕ) (g : ok → ℂ[X]) (f : Bridge.Gf V → W) : Prop :=
  ∀ i : ok × ℕ, 1 ≤ i.2 → i.2 ≤ V.rank → ∀ x : Bridge.Gf V, isTEnv V pl ok i x → ∀ B : Finset (Bridge.Gf V),
    (∀ a ∈ B, isLocEnv V pl ok i a) → Bridge.IsDC J x B → Bridge.dcOp B f = eigOf (q i.1) (g i.1) i.2 • f
open Classical in

def polOf {Pl0 : Type} (ok : Set Pl0) (r : ℕ) (q : Pl0 → ℕ) (c : ok × ℕ → ℂ) (P : Pl0) : ℂ[X] :=
  if h : P ∈ ok then Col.heckePoly r (fun P : ok => q P) c ⟨P, h⟩ else 1
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
def HeckeOps : Prop :=
  (∀ t, HeckeNormal (R.MY 0) (levG _ (R.βY 0) (R.dat0 R.triv)) R.HE (A.ok t) R.pl) ∧
    ∀ i t, HeckeNormal (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (R.HW i (sg0 D A)) (A.ok t) R.pl
def HeckeUpRows : Prop :=
  ∀ (t : T) (f : Pl0 → ℂ[X]), (∀ P ∈ A.ok t, (f P).natDegree ≤ (Yc D 0).rank) → ∀ e : R.HE.H,
    R.HE.e e ∈ hPart (R.MY 0) (levG _ (R.βY 0) (R.dat0 R.triv)) (A.ok t) R.pl A.q f →
      IsDefEig D.sp.X' (levEnv _ R.βX (R.datXt t)).J (A.ok t) R.pl A.q
        (fun P => (f P).comp (C ((A.q P : ℂ) ^ (D.R.m / 2 * D.R.t)) * X) * ((A.fam.R t).blockProd P).map D.what₂.embLL)
        ((R.HX t).e (LinearMap.adjoint (R.Th t) e))
def HeckeUpLifts : Prop :=
  ∀ (i : Fin D.R.m) (t : T) (f : Pl0 → ℂ[X]), (∀ P ∈ A.ok t, (f P).natDegree ≤ (Wc D i).rank) →
    ∀ w : (R.HW i (sg0 D A)).H,
    (R.HW i (sg0 D A)).e w ∈ hPart (R.MW i (sg0 D A)) (levG _ (R.βW i) (R.datWp i R.triv)) (A.ok t) R.pl A.q f →
      IsDefEig (Vc D i) (levEnv _ (R.βV i) (R.datVt i t)).J (A.ok t) R.pl A.q
        (fun P => (f P).comp (C (D.what₂.embLL (A.etaVal P : D.what₂.LL) * (A.q P : ℂ) ^ ((D.R.t + 1) / 2)) * X) *
          ((A.fam.L i t).blockProd P).map D.what₂.embLL)
        ((R.HV i t).e (LinearMap.adjoint (R.thG i t) w))
def LiftsEquivariant : Prop :=
  (∀ t g (v : (A.MtildeCSD t).Forms), R.Th t (R.jX t (A.leftGroupActionRight t g v)) = R.gE g (R.Th t (R.jX t v))) ∧
    ∀ i t g (v : (A.MtCSD i t).Forms),
      R.thG i t (R.jV i t (A.leftGroupActionLift i t g v)) = R.gW i (sg0 D A) g (R.thG i t (R.jV i t v))
variable {R} {F : Face D A}
end Record
end GlobalTheory.AdjBlock
end


