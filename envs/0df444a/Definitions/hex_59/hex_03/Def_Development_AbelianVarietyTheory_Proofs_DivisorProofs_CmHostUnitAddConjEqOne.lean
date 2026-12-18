-- Prove2me | Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:40:08.074465+00:00
-- url     : https://prove2.me/theorems/59036808-d33a-5c72-8efb-1646c4ed32f4
-- title:
--   Cm Host Unit Add Conj Eq One
-- statement:
--   Definitions and structural lemmas for Cm Host Unit Add Conj Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHostUnitAddConjEqOne.lean

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.LowFilt
open GlobalTheory.LowDat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def IsOpp (D : Datum H) (Z Z' : Submodule (𝓞 E) D.La) : Prop :=
  Z ≤ perp D Z ∧ Z' ≤ perp D Z' ∧ (∀ φ : Z →+ ℤ, ∃! b : Z', ∀ a : Z, D.EF a b = φ a) ∧
    ∀ φ : Z' →+ ℤ, ∃! a : Z, ∀ b : Z', D.EF a b = φ b
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
def Cois (D : Datum H) (y : D.La →ₗ[𝓞 E] X) (n : ℕ) : Prop :=
  (∀ x, ∃ a e, y a = x + n • e) ∧
    ∀ a, (∀ b, (∃ e, y b = n • e) → (n : ℤ) ∣ D.EF a b) → ∃ e, y a = n • e
def KerIs (D : Datum H) (y : D.La →ₗ[𝓞 E] X) (Z : Submodule (𝓞 E) D.La) (n : ℕ) : Prop :=
  ∀ a, (∃ e, y a = n • e) ↔ ∃ b ∈ perp D Z, ∃ e, a = b + n • e
abbrev img (D : Datum H) (y : D.La →ₗ[𝓞 E] X) (Z : Submodule (𝓞 E) D.La) (I : Ideal (𝓞 E)) : Submodule (𝓞 E) X :=
  Z.map y ⊔ I • (⊤ : Submodule (𝓞 E) X)
def Improves (D : Datum H) (y : D.La →ₗ[𝓞 E] X) (n : ℕ) (𝔭 : Ideal (𝓞 E)) (Z Z' Z'' : Submodule (𝓞 E) D.La) : Prop :=
  IsOpp D Z Z'' ∧ (∀ 𝔮 : Ideal (𝓞 E), 𝔮.IsMaximal → (n : 𝓞 E) ∈ 𝔮 → img D y Z' 𝔮 ≤ img D y Z'' 𝔮) ∧
    ¬ img D y Z'' 𝔭 ≤ img D y Z' 𝔭
variable {D : Datum H} {Z Z' : Submodule (𝓞 E) D.La}
end GlobalTheory.LowFilt


