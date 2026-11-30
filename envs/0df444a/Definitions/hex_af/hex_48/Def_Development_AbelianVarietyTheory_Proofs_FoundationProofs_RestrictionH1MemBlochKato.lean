-- Prove2me | Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T17:35:09.679748+00:00
-- url     : https://prove2.me/theorems/af48aafd-5d00-563d-856c-397692d3cba9
-- title:
--   Restriction H1 Mem Bloch Kato
-- statement:
--   Definitions and structural lemmas for Restriction H1 Mem Bloch Kato, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RestrictionH1MemBlochKato.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
namespace GlobalTheory.BKIntegralToRational
section Bridge
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O₀ : Type} [CommRing O₀] [Algebra ℤ_[l] O₀] [TopologicalSpace O₀]
  (Bw : LocBridge l E Ω Gw O₀) (P : LocPrime l) {m : ℕ}
end Bridge
section Main
variable (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ)
variable (ψ : GE D →* (D.ntw.Ok i k)ˣ) (v : PlE D.host) (hv : v ∈ placesOver D.host.E (D.ntw.l i))
  (hψ : ∀ σ ∈ decAt D v, ψ σ = 1)
end Main
end GlobalTheory.BKIntegralToRational


