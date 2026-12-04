-- Prove2me | Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T12:46:25.930235+00:00
-- url     : https://prove2.me/theorems/ddaeeaa6-3da9-5fa9-a4a0-9dde6f74158e
-- title:
--   Chart Is Localization Away
-- statement:
--   Definitions and structural lemmas for Chart Is Localization Away, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartIsLocalizationAway.lean

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Theorems.hex_f3.hex_f6.Thm_CrystallineSemistableComparison_Pb_refl
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
section Abstract
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {Q : ObjectProperty C} (hQ : Cosieve Q)
end Abstract
section Sec
variable {K : Type} [Field K] {Z Y : Scheme.{0}}
def secRes (q : Z ⟶ Spec (CommRingCat.of K)) {V V' : Z.Opens} (h : V' ≤ V) : Sec q V →ₐ[K] Sec q V' :=
  { rs h with
    commutes' := fun x => by
      change (Z.presheaf.map (homOfLE h).op).hom ((q.appLE ⊤ V le_top).hom _) = (q.appLE ⊤ V' le_top).hom _
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map] }
def secPull (q : Z ⟶ Spec (CommRingCat.of K)) (π : Y ⟶ Z) {V : Z.Opens} {D : Y.Opens} (h : D ≤ π ⁻¹ᵁ V) : Sec q V →ₐ[K] Sec (π ≫ q) D :=
  { (π.appLE V D h).hom with
    commutes' := fun x => by
      change (π.appLE V D h).hom ((q.appLE ⊤ V le_top).hom _) = ((π ≫ q).appLE ⊤ D le_top).hom _
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE] }
end Sec
section Chart
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z} {d : ℕ} {V : Z.Opens}
end Chart
def eqvOf {K : Type} [CommRing K] {X X' : CommAlgCat.{0} K} (e : X = X') : X ≃ₐ[K] X' := by
  subst e; exact AlgEquiv.refl
section Main
end Main
end GlobalTheory.CompanionTheory.ChartBijOf


