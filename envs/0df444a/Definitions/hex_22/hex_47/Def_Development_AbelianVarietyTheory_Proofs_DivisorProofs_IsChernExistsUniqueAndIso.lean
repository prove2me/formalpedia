-- Prove2me | Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:33:05.879063+00:00
-- url     : https://prove2.me/theorems/2247cbe7-4327-57b0-99dd-359a6aad3f7b
-- title:
--   Is Chern Exists Unique And Iso
-- statement:
--   Definitions and structural lemmas for Is Chern Exists Unique And Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
namespace GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}
universe v u
variable {C : Type u} [Category.{v} C] (G : C ⥤ Thick γ s)
def evU {B : Type} [CommRing B] (x : Sp B ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U)ˣ →* Bˣ :=
  Units.map (evalAt x U h : Γ(X, U) →* B)
def coarsen {ι ι' : Type} (U : ι → X.Opens) (U' : ι' → X.Opens) (h : ∀ j, ∃ i, U' j ≤ U i) :
    CoefMap (RingHom.id R) ((IsSmall γ s U).ι ⋙ O γ s) ((IsSmall γ s U').ι ⋙ O γ s) where
  G := ObjectProperty.lift _ (IsSmall γ s U').ι fun T ↦
    T.property.elim fun j hj ↦ (h j).elim fun i hi ↦ ⟨i, fun p _ ↦ hi (hj (Set.mem_univ p))⟩
  α T := RingHom.id T.obj.B
  naturality _ _ := rfl
  smul _ _ _ := rfl
end GlobalTheory.Cris.ChernExists
namespace GlobalTheory.Cris
end GlobalTheory.Cris


