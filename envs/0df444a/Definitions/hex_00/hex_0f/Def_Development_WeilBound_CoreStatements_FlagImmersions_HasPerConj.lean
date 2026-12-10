-- Prove2me | Definitions.hex_00.hex_0f.Def_Development_WeilBound_CoreStatements_FlagImmersions_HasPerConj
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_HasPerConj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T15:25:08.885236+00:00
-- url     : https://prove2.me/theorems/000f7b8d-f87a-5bc7-b2a0-8461157a31f5
-- title:
--   Has Per Conj
-- statement:
--   Definitions and structural lemmas for Has Per Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/HasPerConj.lean

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_58.hex_b0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnif
import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_VolumeEquality_Pieces
import Definitions.hex_a8.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugateUniversalFamily
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace RootFieldNumerics
open AlgebraicGeometry CategoryTheory Limits NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp SheetDecomposition
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K]
  {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
def HasPer {n : ℕ} (V : Set (Fin n → ℂ)) (z : (Fin n → ℂ) → (Sp ℂ ⟶ 𝔐.X)) (t₀ : Fin n → ℂ) : Prop :=
  ∃ (g : ℕ) (Λ : Type) (_ : AddCommGroup Λ) (_ : Module (𝓞 E) Λ) (R : (Fin n → ℂ) → RiemLat E g Λ) (V' : Set (Fin n → ℂ)),
    IsOpen V' ∧ t₀ ∈ V' ∧ V' ⊆ V ∧ IsHolFam V' R ∧ VecAt 𝔐 R z t₀
end RootFieldNumerics


