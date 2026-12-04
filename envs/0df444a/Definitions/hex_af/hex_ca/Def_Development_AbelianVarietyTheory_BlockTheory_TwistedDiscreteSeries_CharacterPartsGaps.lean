-- Prove2me | Definitions.hex_af.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CharacterPartsGaps
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CharacterPartsGaps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:38:16.084275+00:00
-- url     : https://prove2.me/theorems/afca3f35-3dfa-5297-8d06-e03ddd7e6390
-- title:
--   Character Parts Gaps
-- statement:
--   Definitions and structural lemmas for Character Parts Gaps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/CharacterPartsGaps.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
namespace GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps
def Gap (D : D7) : Prop :=
  ∀ (τ : D.what₂.Tau) (n : ℕ), n + 1 < D.R.r →
    (D.R.r : ℚ) ≤ Formalism.L2.NTheta.lamAt (D.hc τ) n - Formalism.L2.NTheta.lamAt (D.hc τ) (n + 1)
def finS (D : D7) : Finset (HeightOneSpectrum (𝓞 D.host.F)) :=
  primesOf ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.F)
abbrev EigSys (D : D7) : Type := HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ
section
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
def EEc (P : LevelP R.Pg D.R.r ℂ) (c : EigSys D) : Submodule ℂ (MMap (R.MY 0)) :=
  partDual R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 P)) (levChi _ (R.βY 0) (R.dat0 P)) (finS D) c ⊓ R.EEat P
def Wc' (i : Fin D.R.m) (P : LevelP R.Pg D.R.r ℂ) (c : EigSys D) : Submodule ℂ (MMap (R.MW i (sg0 D A))) :=
  partFull R.θ (R.MW i (sg0 D A)) (levS _ (R.βW i) (R.datWp i P)) (levChi _ (R.βW i) (R.datWp i P)) (finS D) c ⊓
    R.Wat i (sg0 D A) P
def MatchAt (P P' : LevelP R.Pg D.R.r ℂ) : Prop :=
  ∀ (i : Fin D.R.m) (c : EigSys D),
    FiniteDimensional ℂ (EEc R P c) ∧ FiniteDimensional ℂ (Wc' R i P' c) ∧
      Module.finrank ℂ (EEc R P c) = Module.finrank ℂ (Wc' R i P' c)
def MatchAll : Prop :=
  MatchAt R R.triv R.triv ∧ ∀ b : Bool, MatchAt R (R.levR F b) (R.levL F b (sg0 D A))
end
def PartsMatch : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A),
    Gap D → GlobalTheory.GLq.ESerTie D → R.toLevCh.Is A.μ0 → R.IsGrp F → IsInfFam R.θ → MatchAll R F
def PartsMatchChar : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A),
    Gap D → GlobalTheory.GLq.ESerTie D → R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsFam → R.IsModels → R.IsChain → R.IsThP → R.IsScal F →
      MatchAll R F
end GlobalTheory.IndefiniteRowSideFullHecke.CharacterMatchingGaps
end


