-- Prove2me | Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:46:17.048154+00:00
-- url     : https://prove2.me/theorems/de5e85ef-7d0a-5604-94c1-34b14be6618e
-- title:
--   Rank Weight Component Eq
-- statement:
--   Definitions and structural lemmas for Rank Weight Component Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankWeightComponentEq.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_33.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisedDualSystem
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEltInvDivAtSplitLab
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem
open Formalism.IndefR.Bridge (IsDC SplitOff)
open scoped TensorProduct
namespace GlobalTheory.HeckeParts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Group
variable {G : Type} [Group G]
end Group
section Poly
open Formalism.L2.Col
variable {L : Type} [Field L]
def CentralRel (r : ℕ) (a b : ℕ → L) : Prop := a 0 = 1 ∧ b 0 = 1 ∧ ∀ k, k ≤ r → b k = a (r - k) * b r
end Poly
section Local
variable {D : D7} {V : HSp D}
def SphAt (J : Subgroup (GA D V)) (χ : GA D V → ℂ) (P : HeightOneSpectrum (𝓞 D.host.E)) : Prop :=
  ∀ e f, IsPrimeIdem P e f → (∀ g, SuppF V f g → (g ∈ J ↔ g ∈ KsphC V ∅)) ∧ (∀ g ∈ J, SuppF V f g → χ g = 1) ∧
    ∀ k ∈ J, ∃ k₁ ∈ J, ∃ k₂ ∈ J, SuppF V f k₁ ∧ SuppF V (1 - f) k₂ ∧ k = k₁ * k₂
variable {P : HeightOneSpectrum (𝓞 D.host.E)} {e : Formalism.L2.Theta.AE D}
variable {S : D.what₂.Tau → SPar} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {M : DSModel V S}
  {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))} {c : Sys D}
end Local
section Lev
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
  {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {M : DSModel V S}
variable {β : GL (Fin V.rank) (EAf D)} {r t : ℕ} {hr : r ≤ V.rank} {Pg : Finset (Pl D.host.E)}
  {χ : ℕ → ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} {ξ : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ}
variable {Pl0 : Type} {ok : Set Pl0} {pl : Pl0 → Pl D.host.E} {q : Pl0 → ℕ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
def GoodPl (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (Pg : Finset (Pl D.host.E)) (ok : Set Pl0) (pl : Pl0 → Pl D.host.E)
    (q : Pl0 → ℕ) (Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))) : Prop :=
  ∀ P ∈ ok, (q P : ℂ) ≠ 0 ∧ OffS D Sb (pl P) ∧ Formalism.HermitianLatticesTheory.conjIdeal (K := D.host.E) (pl P).asIdeal ≠ (pl P).asIdeal ∧
    ∀ L : LevDat D.host.E ℂ V.rank, L.Pg = Pg → L.Q = ∅ → SphAt (levG V β L) (levChi V β L) (pl P)
end Lev
section Record
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def RowsSpan (R : RealDat D A Ks) : Prop := ⨆ p, R.EEp p = ⊤
def LiftsSpan (R : RealDat D A Ks) : Prop :=
  ∀ i : Fin D.R.m, ⨆ p, R.Wp i p = (R.Wat i (sg0 D A) R.triv).comap (R.HW i (sg0 D A)).e
def SplitDetRow (R : RealDat D A Ks) (F : Face D A) : Prop := ∀ s : ℕ, A.fam.Ok s → R.Char F → SplitDet R
def SpanRow (R : RealDat D A Ks) (F : Face D A) : Prop := ∀ s : ℕ, A.fam.Ok s → R.Char F → RowsSpan R ∧ LiftsSpan R
variable {R : RealDat D A Ks} {F : Face D A} {s : ℕ}
end Record
end GlobalTheory.HeckeParts
end


