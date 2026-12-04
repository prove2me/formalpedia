-- Prove2me | Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainCompatibleTwistTransport
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainCompatibleTwistTransport
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:47:36.392163+00:00
-- url     : https://prove2.me/theorems/dd3150ed-e109-5e05-91ad-bae35b57da55
-- title:
--   Chain Compatible Twist Transport
-- statement:
--   Definitions and structural lemmas for Chain Compatible Twist Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChainCompatibleTwistTransport.lean

import Mathlib
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColPeriodCompare
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke
section Mem
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (L : Type) [Field L]
def unramOff (S : Set ℕ) (v : HeightOneSpectrum (𝓞 F)) : Subgroup (Chr F E L) :=
  ⟨⟨⟨fun x => ∀ t : Set (Chr F E L), (∃ K : Subgroup (Chr F E L), (fun y => ∀ t' : Set (Chr F E L),
      (∃ _ : (∃ _ : ¬ GoodPl E S v, kills Lˣ (inertAt E v) = K), (K : Set (Chr F E L)) = t') → t' y) = t) → t x,
    (⨅ _ : ¬ GoodPl E S v, kills Lˣ (inertAt E v)).mul_mem'⟩, (⨅ _ : ¬ GoodPl E S v, kills Lˣ (inertAt E v)).one_mem'⟩,
    (⨅ _ : ¬ GoodPl E S v, kills Lˣ (inertAt E v)).inv_mem'⟩
def IsTwist (S : Set ℕ) (x : Chr F E L) : Prop :=
  x ∈ finChar F E L ⊓ kills Lˣ (idF F E).range ⊓ (⨅ v : HeightOneSpectrum (𝓞 F), kills Lˣ (wildAt E v)) ∧
    ∀ t : Set (Chr F E L), (∃ K : Subgroup (Chr F E L), (fun y => ∀ t' : Set (Chr F E L),
      (∃ _ : (∃ v, unramOff F E L S v = K), (K : Set (Chr F E L)) = t') → t' y) = t) → t x
end Mem
section Transport
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S S' : Set ℕ}
  {χ : Chr X.F X.E X.K} (h : IsTwist X.F X.E X.K S χ) (h' : IsTwist X.F X.E X.K S' χ)
  (cst : LocCst X (uSG Pr.vGs (QE sel χ))) (L : ChIdx X Pr R (QE sel χ))
end Transport
section Chain
variable (D : D7) (EX : ErrX D) (Ch : Chars (ColumnAvoidanceConditions.fieldsOf D) (ColumnAvoidanceConditions.primesOf D EX) D.R.m)
  (m0 : Fin D.R.m → Formalism.L2.Host.HChar D.host.E)
  (sel : HeightOneSpectrum (𝓞 (ColumnAvoidanceConditions.fieldsOf D).F) → HeightOneSpectrum (𝓞 (ColumnAvoidanceConditions.fieldsOf D).E)) {S S' : Set ℕ}
  (A : Amb (ColumnAvoidanceConditions.fieldsOf D)) (u : D.what₂.Word) (μ : D.what₂.Tup)
end Chain
end GlobalTheory.ColPeriodCompare


