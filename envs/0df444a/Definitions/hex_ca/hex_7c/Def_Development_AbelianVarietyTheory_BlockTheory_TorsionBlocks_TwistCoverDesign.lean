-- Prove2me | Definitions.hex_ca.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistCoverDesign
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TwistCoverDesign
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:31:14.825153+00:00
-- url     : https://prove2.me/theorems/ca7cc4d0-9252-5451-aa3f-4a952069ea42
-- title:
--   Twist Cover Design
-- statement:
--   Definitions and structural lemmas for Twist Cover Design, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/TwistCoverDesign.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.TwistCoverDesign
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj Formalism.L2.Indef Formalism.IndefR.Links
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Level)
variable {D : D7}
abbrev Place (D : D7) : Type := HeightOneSpectrum (𝓞 D.host.E)
abbrev ModHost (D : D7) : Type := ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E
def conjIdeal (H : ModHost D) (I : Ideal (𝓞 D.host.E)) : Ideal (𝓞 D.host.E) :=
  I.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E)
def PrimeToAA (D : D7) (P : Place D) : Prop := FractionalIdeal.count D.host.E P D.host.AA = 0
structure IsDesignLevel (P : Formalism.L2.Host.PiBar D.host) (H : ModHost D) (l : Level H) : Prop where
  root : (H.rt : D.host.E) = D.host.sqrtMinusD
  level : l.M = D.host.g 0 * D.host.g 1
  half : l.Mb = ∏ k, (P.pb k).asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E))
structure TwistGuard (D : D7) (Q : Finset (Place D)) : Prop where
  onePrime : ∀ P ∈ Q, ∀ P' ∈ Q, ∀ q : ℕ, q.Prime → (q : 𝓞 D.host.E) ∈ P.asIdeal → (q : 𝓞 D.host.E) ∈ P'.asIdeal →
    P.under (𝓞 D.host.K) = P'.under (𝓞 D.host.K)
  primeToC : ∀ P ∈ Q, ((Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal
structure IsCoverHalf {H : ModHost D} (l : Level H) (Q : Finset (Place D)) (n : ℕ) (I : Ideal (𝓞 D.host.E))
    (l₂ : Level H) : Prop where
  squarefree : Squarefree n
  primes : ∀ q : ℕ, q.Prime → (q ∣ n ↔ ∃ P ∈ Q, (q : 𝓞 D.host.E) ∈ P.asIdeal)
  coprime : Nat.Coprime n l.M
  level : l₂.M = l.M * n
  aux : l₂.A = l.A
  half : l₂.Mb = l.Mb * I
  norm : I * conjIdeal H I = Ideal.span {(n : 𝓞 D.host.E)}
  conj_coprime : I ⊔ conjIdeal H I = ⊤
  places_dvd : ∀ P ∈ Q, P.asIdeal ∣ I
def AAPrimeToLevel {H : ModHost D} (l : Level H) : Prop :=
  ∀ P : Place D, (P.asIdeal ∣ l.Mb ∨ P.asIdeal ∣ conjIdeal H l.Mb) → PrimeToAA D P
def HalvesAt {H : ModHost D} (l : Level H) (Pg Q : Finset (Place D)) : Prop :=
  l.Mb = ∏ P ∈ Pg, P.asIdeal ∧
    ∃ (n : ℕ) (I : Ideal (𝓞 D.host.E)) (l₂ : Level H), IsCoverHalf l Q n I l₂ ∧ AAPrimeToLevel l₂
def HalfOfLevelAndCover : Prop :=
  ∀ (D : D7) (T : Type) (L : LevCh D T) (μ0 : T), L.Is μ0 →
    ∀ (H : ModHost D) (l : Level H), IsDesignLevel L.C.P H l →
      ∀ t : T, TwistGuard D (L.Q t) → HalvesAt l L.Pg (L.Q t)
def HalfOfLevelAndCoverReal : Prop :=
  ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m)
    (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 →
    ∀ C : Core D, LawsM C → C.pb = R.C.P.pb →
      ∀ t : T, TwistGuard D (R.Q t) → HalvesAt C.Q.l R.Pg (R.Q t)
end GlobalTheory.IndefiniteRowSideFullHecke.TwistCoverDesign


