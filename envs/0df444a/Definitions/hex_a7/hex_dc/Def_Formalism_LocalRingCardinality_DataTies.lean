-- Prove2me | Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
-- name    : Formalism_LocalRingCardinality_DataTies
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T03:55:38.333705+00:00
-- url     : https://prove2.me/theorems/a7dca796-bf85-5d80-b3fe-3e056a15fd63
-- title:
--   Data Ties
-- statement:
--   Definitions and structural lemmas for Data Ties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataTies.lean

import Definitions.hex_cc.hex_66.Def_Formalism_LocalRingCardinality_DataParamsS
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S
noncomputable section
namespace Formalism.BasicNotions
def cdScaleTie (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (P Q : ℕ) (e : Fin P ⊕ Fin Q ≃ Fin n),
    (∀ i, ε (e (Sum.inl i)) = true) → (∀ j, ε (e (Sum.inr j)) = false) →
    ∀ A : Set (Formalism.REAL.UJ ε), MeasurableSet A →
      ((D.s.cdScale n ε : ENNReal) • Formalism.REAL.muG ε) A =
        D.cd.cd P Q {g | ∃ a ∈ A, umat a = Matrix.reindex e e (Formalism.BasicNotions.UpqT.mat g)}
def dsigTie (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (τ : D.what₂.Tau) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ → (H →L[ℂ] H)) (d : ℝ),
    IsDS (epsSH D.R) (lamSH D.R (D.hc τ)) σ →
    IsFdeg ((D.s.cdScale _ (epsSH D.R) : ENNReal) • Formalism.REAL.muG (epsSH D.R)) σ d → d = D.dsig τ
def TwCoverPair (D : Formalism.BasicNotions.D7) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ↥D.LL0),
    ((p : ℕ) : NumberField.RingOfIntegers ↥D.LL0) ∈ w.asIdeal →
    (∃ w' : D.what₂.places.Pl, D.what₂.muAt w' ≠ D.what₂.mu0 ∧
      ∀ x : NumberField.RingOfIntegers ↥D.LL0, x ∈ w.asIdeal ↔ 0 < D.what₂.places.val w' ((x : ↥D.LL0) : D.what₂.LL)) →
    ∃ i, D.ntw.l i = p ∧
      ((∀ x : NumberField.RingOfIntegers ↥D.LL0, x ∈ w.asIdeal ↔ ∃ y ∈ IsLocalRing.maximalIdeal (D.ntw.O0 i),
          algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y = D.ntw.emb0 i (x : ↥D.LL0)) ∨
       (∀ x : NumberField.RingOfIntegers ↥D.LL0, x ∈ w.asIdeal ↔ ∃ y ∈ IsLocalRing.maximalIdeal (D.ntw.O0 i),
          algebraMap (D.ntw.O0 i) (FractionRing (D.ntw.O0 i)) y = D.ntw.emb0b i (x : ↥D.LL0)))
structure Ties (D : D7) : Prop where
  cdScale_tie : cdScaleTie D
  dsig_tie : dsigTie D

  bu_def : Rows.BuDefQ D.what₂

  tw_cover : TwCoverPair D

  baseField_isGalois : IsGalois ℚ ↥D.LL0

  ft_occ : ∀ π, (∃ σ, D.what₂.ft σ = π) ∨ ∃ σ, D.what₂.ft0 σ = π
def GoodFTAll (D : Formalism.BasicNotions.D7) : Prop := ∀ σ, D.nd.goodRow σ
end Formalism.BasicNotions
end


