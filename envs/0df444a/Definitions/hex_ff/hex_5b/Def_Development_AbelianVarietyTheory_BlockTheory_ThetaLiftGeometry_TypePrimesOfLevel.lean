-- Prove2me | Definitions.hex_ff.hex_5b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TypePrimesOfLevel
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TypePrimesOfLevel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:21:58.077927+00:00
-- url     : https://prove2.me/theorems/ff5bf41f-910b-5b86-9130-a62b7967e807
-- title:
--   Type Primes Of Level
-- statement:
--   Definitions and structural lemmas for Type Primes Of Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/TypePrimesOfLevel.lean

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLevelStabilisers
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col
section Generic
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable (E n SG) in

def unipLevel : Subgroup (GLG E n SG) :=
  Subgroup.pi Set.univ fun w : SG => uniUT n (𝓞 E ⧸ w.1.asIdeal) n []
def SameClass (d d' : DecoSet E n ST SG) : Prop :=
  ∃ (γ : UF E n) (h : GLG E n SG), h ∈ unipLevel E n SG ∧ ((γ, h) : UF E n × GLG E n SG) • d = d'
def classStab (d : DecoSet E n ST SG) : Subgroup (UF E n) :=
  (MulAction.stabilizer (UF E n × GLG E n SG) d ⊓ (⊤ : Subgroup (UF E n)).prod (unipLevel E n SG)).map
    (MonoidHom.fst (UF E n) (GLG E n SG))
def IsReps {ι : Type} (rep : ι → DecoSet E n ST SG) : Prop :=
  ∀ d : DecoSet E n ST SG, ∃! c, SameClass (rep c) d
def IsStabOf {G : Type} [Group G] (j : G →* UF E n) (d : DecoSet E n ST SG) : Prop :=
  Function.Injective j ∧ j.range = classStab d
end Generic
variable (D : D7)
def conjInt : 𝓞 D.host.E →+* 𝓞 D.host.E :=
  RingOfIntegers.mapRingHom (D.host.conj : D.host.E →+* D.host.E)
def condE : ℕ := D.host.QS * D.host.q * D.host.d
def TypeGenTie (πg : Fin 2 → 𝓞 D.host.E) : Prop :=
  ∀ i, (πg i : D.host.E) ∈ D.host.K ∧ πg i * conjInt D (πg i) = (D.host.g i : 𝓞 D.host.E) ∧
    ((condE D : ℕ) : 𝓞 D.host.E) ∣ πg i - 1
def LevelGenTie (πT : D.what₂.Word → 𝓞 D.host.E) : Prop :=
  ∀ u, (πT u : D.host.E) ∈ D.host.K ∧ πT u * conjInt D (πT u) = ((D.mem u).A.T : 𝓞 D.host.E) ∧
    ((condE D * (D.host.g 0 * D.host.g 1) ^ 2 : ℕ) : 𝓞 D.host.E) ∣ πT u - 1
open Classical in

def typePrimes (πg : Fin 2 → 𝓞 D.host.E) : Finset (HeightOneSpectrum (𝓞 D.host.E)) :=
  divs (conjInt D (πg 0)) ∪ divs (conjInt D (πg 1))
abbrev ColPt (πg : Fin 2 → 𝓞 D.host.E) (π : 𝓞 D.host.E) : Type :=
  letI := D.host.cmStar; DecoSet D.host.E (D.R.N 0) (divs π) (typePrimes D πg)
abbrev UCol : Type := ↥(@UF D.host.E _ D.host.cmStar (D.R.N 0))
def ClassTie (πg : Fin 2 → 𝓞 D.host.E) (πT : D.what₂.Word → 𝓞 D.host.E)
    (rep : ∀ u μ, (D.chTw u μ).cls 0 → ColPt D πg (πT u)) : Prop :=
  letI := D.host.cmStar
  ∀ u μ, IsReps (rep u μ)
def StabTie (πg : Fin 2 → 𝓞 D.host.E) (πT : D.what₂.Word → 𝓞 D.host.E)
    (rep : ∀ u μ, (D.chTw u μ).cls 0 → ColPt D πg (πT u))
    (j : ∀ u μ (c : (D.chTw u μ).cls 0), (D.chTw u μ).stab 0 c →* UCol D) : Prop :=
  letI := D.host.cmStar
  ∀ u μ c, IsStabOf (j u μ c) (rep u μ c)
def TypePrimesLarge : Prop := ∀ i, 2 * D.R.f * D.R.k + 1 < D.host.g i
def ColumnStabTrivial_at (_Dx : DivX D) (_Tw : TwForms D) (_E : KerEnt D _Dx _Tw)
    (πg : Fin 2 → 𝓞 D.host.E) (πT : D.what₂.Word → 𝓞 D.host.E)
    (rep : ∀ u μ, (D.chTw u μ).cls 0 → ColPt D πg (πT u))
    (j : ∀ u μ (c : (D.chTw u μ).cls 0), (D.chTw u μ).stab 0 c →* UCol D) : Prop :=
  TypePrimesLarge D → TypeGenTie D πg → LevelGenTie D πT → ClassTie D πg πT rep → StabTie D πg πT rep j →
    ∀ (u : D.what₂.Word) (μ : D.what₂.Tup),
      (D.chTw u μ).StabZero ∧ ∀ c, (D.chTw u μ).wt 0 c = 1
end GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLevelStabilisers
end


