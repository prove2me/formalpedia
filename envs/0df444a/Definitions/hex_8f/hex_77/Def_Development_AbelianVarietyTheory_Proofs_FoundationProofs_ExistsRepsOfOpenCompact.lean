-- Prove2me | Definitions.hex_8f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfOpenCompact
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:00:34.317485+00:00
-- url     : https://prove2.me/theorems/8f77c4ad-965f-5546-a3f1-7a4d6a1f0ea4
-- title:
--   Exists Reps Of Open Compact
-- statement:
--   Definitions and structural lemmas for Exists Reps Of Open Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRepsOfOpenCompact.lean

import Mathlib
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
import Definitions.hex_e1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TendstoSmulZeroOfCompact
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT
open scoped TensorProduct Matrix ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RepsObj
open GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting hiding levJ
section Space
variable {D : D7}
end Space
section Levels
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.DIV
variable {D : D7} {T : Type} (L : LevCh D T) (i : Fin D.R.m) (t : T)
def RepsGeomAt {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (l : Level H) (N : ℕ) : Prop :=
  ∃ (n : ℕ) (h : Fin n → Bridge.Gf (Vc D i)) (J' : Subgroup (Bridge.Gf (Vc D i))) (bad : ℕ) (Lh : Fin n → Lat (Vc D i))
    (gam : Fin n → ℕ) (vol : ℝ) (La : Fin n → GenLat D.host.E (Vc D i).rank) (Nc : Fin n → ℕ),
    IsBad L t bad ∧ N ∣ bad ∧ IsSubLev (Vc D i) (GlobalTheory.IndefiniteRowSideFullHecke.SublevelSplitting.levJ L i t) J' vol ∧
      IsAdReps (Vc D i) (L.ΛV i) J' bad h Lh gam ∧ IsLatReps (Vc D i) (L.ΛV i) bad Lh ∧
      RepsOK (l := l) bad La Nc gam ∧ LatPin Lh La
end Levels
open ReciprocityTheory.ChartRestriction.G.Geo.Tor in

def ChoiceWithReps (D : D7) : Prop :=
  ∀ C : Formalism.L2.Host.CharFrame D, ∃ L : LevCh D Unit, L.C = C ∧ L.Is () ∧
    ∀ (i : Fin D.R.m) (N : ℕ), 0 < N → RepsAt L i () N ∧
      ∀ (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (l : Level H), RepsGeomAt L i () l N
section Record
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.DIV
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (K' : Type) [Field K']
def RepsEx : Prop :=
  ∀ (t : T0) (b : ℕ), 0 < b →
    ∃ (Cl : Type) (_ : Fintype Cl) (h : Cl → GA D (Vc D i)) (J' : Subgroup (Bridge.Gf (Vc D i))) (bad : ℕ)
      (Lh : Cl → Lat (Vc D i)) (gam : Cl → ℕ) (vol : K'),
      RepsR R i t h bad J' Lh gam vol ∧ b ∣ bad ∧ (∀ k, 0 < gam k) ∧ vol ≠ 0
def RepsAll : Prop :=
  ∀ (t : T0) (bad : ℕ) (J' : Subgroup (Bridge.Gf (Vc D i))), bad ≠ 0 →
    (∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → ((bad : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) → J' ≤ levJ R i t →
    IsOpen (J' : Set (Bridge.Gf (Vc D i))) →
    ∃ (n : ℕ) (h : Fin n → GA D (Vc D i)) (Lh : Fin n → Lat (Vc D i)) (gam : Fin n → ℕ) (vol : K'),
      RepsR R i t h bad J' Lh gam vol ∧ (∀ k, 0 < gam k) ∧ (CharZero K' → vol ≠ 0)
def RepsExCov : Prop :=
  ∀ {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} (Xo : Moduli Dw l) (c : Coeff l)
    {Tp : Type} (tup : Tp → T0) (dδ : Tp → DeltaDat Xo c (Vc D i).rank),
    ∃ (Cl : Tp → Type) (_ : ∀ t, Fintype (Cl t)) (h : ∀ t, Cl t → GA D (Vc D i))
      (J' : Tp → Subgroup (Bridge.Gf (Vc D i))) (bad : Tp → ℕ)
      (Lh : ∀ t, Cl t → Lat (Vc D i)) (gam : ∀ t, Cl t → ℕ) (vol : Tp → K')
      (La : ∀ t, Cl t → GenLat D.host.E (Vc D i).rank) (Nc : ∀ t, Cl t → ℕ),
      (∀ t, RepsR R i (tup t) (h t) (bad t) (J' t) (Lh t) (gam t) (vol t) ∧ vol t ≠ 0) ∧
      (∀ t, 0 < bad t ∧ BadPin (bad t) (D.host.QS * D.host.q) D.host.d (D.host.g 0 * D.host.g 1)) ∧
      RepsCov Xo c Cl dδ bad Lh La Nc gam
end Record
end GlobalTheory.RepsObj
end


