-- Prove2me | Definitions.hex_99.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ConjugacyRepresentativeSystems
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ConjugacyRepresentativeSystems
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T15:45:04.677179+00:00
-- url     : https://prove2.me/theorems/9977dce1-48d4-53e2-b429-e7d1aa8005b3
-- title:
--   Conjugacy Representative Systems
-- statement:
--   Definitions and structural lemmas for Conjugacy Representative Systems, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/ConjugacyRepresentativeSystems.lean

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems
section Concrete
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable (E n SG) in

def levU : Subgroup (GLG E n SG) :=
  Subgroup.pi Set.univ fun w : SG => uniUT n (𝓞 E ⧸ w.1.asIdeal) n []
def SameCls (d d' : DecoSet E n ST SG) : Prop :=
  ∃ γ : UF E n, ∃ h ∈ levU E n SG, ((γ, h) : UF E n × GLG E n SG) • d = d'
def stabCol (d : DecoSet E n ST SG) : Subgroup (UF E n) :=
  (MulAction.stabilizer (UF E n × GLG E n SG) d ⊓ (⊤ : Subgroup (UF E n)).prod (levU E n SG)).map
    (MonoidHom.fst (UF E n) (GLG E n SG))
def IsRepSys {ι : Type} (rep : ι → DecoSet E n ST SG) : Prop :=
  (∀ c c', SameCls (rep c) (rep c') → c = c') ∧ ∀ d, ∃ c, SameCls (rep c) d
end Concrete
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def conjInt (D : D7) : 𝓞 D.host.E →+* 𝓞 D.host.E :=
  RingOfIntegers.mapRingHom (D.host.conj : D.host.E →+* D.host.E)
def primesT {D : D7} (X : ErrX D) (u : D.what₂.Word) : Finset (HeightOneSpectrum (𝓞 D.host.E)) := divs (X.piT u)
open Classical in

def primesG {D : D7} (X : ErrX D) : Finset (HeightOneSpectrum (𝓞 D.host.E)) :=
  divs (conjInt D (X.piG 0)) ∪ divs (conjInt D (X.piG 1))
abbrev ColPt {D : D7} (X : ErrX D) (u : D.what₂.Word) : Type :=
  DecoSet D.host.E D.R.k (primesT X u) (primesG X)
abbrev ColRep {D : D7} (X : ErrX D) : Type :=
  ∀ (u : D.what₂.Word) (μ : D.what₂.Tup), (D.chTw u μ).cls 0 → ColPt X u
def PiGTie {D : D7} (X : ErrX D) : Prop :=
  ∀ i, X.piG i - 1 ∈ Ideal.span {((D.host.QS * D.host.q * D.host.d : ℕ) : 𝓞 D.host.E)}
def ClsTie {D : D7} {X : ErrX D} (rep : ColRep X) (u : D.what₂.Word) (μ : D.what₂.Tup) : Prop :=
  IsRepSys (rep u μ)
def StabTie {D : D7} {X : ErrX D} (rep : ColRep X) (u : D.what₂.Word) (μ : D.what₂.Tup) : Prop :=
  ∀ c : (D.chTw u μ).cls 0, Nonempty ((D.chTw u μ).stab 0 c ≃* stabCol (rep u μ c))
def Stab0_at (D : D7) (Dx : DivX D) (Tw : TwForms D) (_E : KerEnt D Dx Tw) (X : ErrX D) (rep : ColRep X) : Prop :=
  PiGTie X → Formalism.MainNotions.StandardLattice.GBig D →
    ∀ (u : D.what₂.Word) (μ : D.what₂.Tup), ClsTie rep u μ → StabTie rep u μ → (D.chTw u μ).StabZero
def Stab0_atSize (D : D7) (Dx : DivX D) (Tw : TwForms D) (_E : KerEnt D Dx Tw) (L : SizeData₂ D) (X : ErrX D)
    (rep : ColRep X) : Prop :=
  PiGTie X → Formalism.MainNotions.SizeG L →
    ∀ (u : D.what₂.Word) (μ : D.what₂.Tup), ClsTie rep u μ → StabTie rep u μ → (D.chTw u μ).StabZero
end GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems


