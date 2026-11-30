-- Prove2me | Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T07:50:24.20111+00:00
-- url     : https://prove2.me/theorems/a9ecc5e0-5441-4c03-9d8f-ba894f8833fb
-- title:
--   Development
-- statement:
--   Definitions and structural lemmas for Development, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/Development.lean

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose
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
namespace PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.PairValDefs Matrix IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
def fmat {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (n : (VS D).V ≃ₗ[D.host.E] (VS D).V) : MatR D :=
  fun c b => (if c = b then 1 else 0) +
    (if h : c.val < D.R.rS then G.fl.coefX (n (frame G b) - frame G b) ⟨c.val, h⟩ else 0)
def StepExp : Prop := ∀ (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T : D.host.E} (G : LFlag (VS D) D.R.rS T)
  (n : (VS D).V ≃ₗ[D.host.E] (VS D).V), n ∈ NLam Λ G →
    IsUpUni (fmat D G n) ∧ ∀ b, n (frame G b) = ∑ c, fmat D G n c b • frame G c
def StepGram : Prop := ∀ {T T' : D.host.E} (G : LFlag (VS D) D.R.rS T) (G₁ G₂ : LFlag (VS D) D.R.rS T')
  (n m : (VS D).V ≃ₗ[D.host.E] (VS D).V) (N M : MatR D), n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT →
    (∀ b, n (frame G b) = ∑ c, N c b • frame G c) → (∀ b, m (frame G₁ b) = ∑ c, M c b • frame G₁ c) →
    (∀ a, frame G₂ a = n (m (frame G₁ a))) → Nᴴ * ZhatL G G₂ = ZhatL G G₁ * M
def StepGlob : Prop := ∀ (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T : D.host.E} (G : LFlag (VS D) D.R.rS T)
  (n : (VS D).V ≃ₗ[D.host.E] (VS D).V), n ∈ NLam Λ G → XLam Λ G = XS D G.fl → G.fl.z ∈ Λ →
    ∀ δ ∈ ddS D, ∃ o : 𝓞 D.host.E, (o : D.host.E) = sgUp (fmat D G n) * δ
def StepLoc : Prop := ∀ (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E} (G : LFlag (VS D) D.R.rS T)
  (G₁ G₂ : LFlag (VS D) D.R.rS T') (n m : (VS D).V ≃ₗ[D.host.E] (VS D).V), n ∈ NLam Λ G → m ∈ NLam Λ G₁ →
    (∀ a, frame G₂ a = n (m (frame G₁ a))) → IsFixedConv Λ (gS D) G → IsFixedConv Λ (gS D) G₁ →
    AdmWit Λ (gS D) G G₁ 1 → AdmWit Λ (gS D) G G₂ 1 → G.fl.z ∈ Λ → G₁.fl.z ∈ Λ →
    ∀ P : HeightOneSpectrum (𝓞 D.host.E), ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal →
      P.valuation D.host.E ((sgUp (fmat D G n) + sgUp (fmat D G₁ m)) / (gS D : D.host.E)) ≤ 1
def StepTr : Prop := ∀ y : D.host.E, (∀ δ ∈ ddS D, ∃ o : 𝓞 D.host.E, (o : D.host.E) = y * δ) →
  (∀ P : HeightOneSpectrum (𝓞 D.host.E), ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal →
      P.valuation D.host.E (y / (gS D : D.host.E)) ≤ 1) →
    ∃ k : ℤ, Algebra.trace ℚ D.host.E y = (gS D : ℚ) * k
section Phase
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Phase
end PI.NRCW


