-- Prove2me | solution 1 for GlobalTheory.Cris.isChern_existsUnique_and_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:24:41.832801+00:00
-- url     : https://prove2.me/submissions/2cf4cc4a-975f-4fcd-88d5-1541f0a3d1ac

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
import Theorems.hex_63.hex_cc.Thm_GlobalTheory_Cris_ChernExists_exists_isChern
import Theorems.hex_ef.hex_c2.Thm_GlobalTheory_Cris_ChernExists_eq_of_iso
import Theorems.hex_1d.hex_d8.Thm_GlobalTheory_Cris_ChernExists_lbIso_refl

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
open GlobalTheory GlobalTheory.Cris
namespace GlobalTheory.Cris
theorem _root_.solution (R : Type) [CommRing R] (I : Ideal R) (κ : DividedPowers I)
    (X : Scheme.{0}) (s : X ⟶ Sp R) :
    (∀ L : LB X, L.IsLB → ∃! z, IsChern κ s L z) ∧
      (∀ L M : LB X, L.IsLB → M.IsLB → LBIso L M → ∀ z, IsChern κ s L z → IsChern κ s M z) := by
  refine ⟨fun L hL ↦ ?_, fun L M hL hM h z hz ↦ ?_⟩
  · obtain ⟨z, hz⟩ := ChernExists.exists_isChern (γ := κ) (s := s) L hL
    exact ⟨z, hz, fun z' hz' ↦ ChernExists.eq_of_iso hL hL (ChernExists.lbIso_refl hL) hz hz'⟩
  · obtain ⟨z', hz'⟩ := ChernExists.exists_isChern (γ := κ) (s := s) M hM
    exact ChernExists.eq_of_iso hL hM h hz hz' ▸ hz'
end GlobalTheory.Cris
