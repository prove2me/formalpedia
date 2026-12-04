-- Prove2me | Definitions.hex_cd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFinsetInf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFinsetInf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T13:21:03.37078+00:00
-- url     : https://prove2.me/theorems/cd570408-ebd6-5f9f-b191-272f5ff3b722
-- title:
--   Affine Finset Inf
-- statement:
--   Definitions and structural lemmas for Affine Finset Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineFinsetInf.lean

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageInfOfIsSeparatedOver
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
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
namespace GlobalTheory.CompanionTheory.RelInjAbs
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
section Cxs
variable {R : Type} [CommRing R]
end Cxs
section Abs
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} (m : CH.Mor F F' (RingHom.id R))
  {ι : Type} [DecidableEq ι]
theorem capU_map (U : ι → ObjectProperty C) (U' : ι → ObjectProperty C') (hm : ∀ α T, U' α T → U α (m.G.obj T))
    (S : Finset ι) : ∀ T, capU U' S T → capU U S (m.G.obj T) := fun T hT =>
  ⟨let ⟨α, hα⟩ := hT.1; ⟨α, hm α T hα⟩, fun α h => hm α T (hT.2 α h)⟩
def covHom (U : ι → ObjectProperty C) (U' : ι → ObjectProperty C') {Q : ObjectProperty C} {Q' : ObjectProperty C'}
    (hQ : Cosieve Q) (hQ' : Cosieve Q') (hm : ∀ α T, U' α T → U α (m.G.obj T)) (h' : ∀ T, Q' T → Q (m.G.obj T)) :
    (covSy F U hQ).Hom (covSy F' U' hQ') where
  φ S := RC.mor m hQ hQ' (capU_map m U U' hm S) h'
  nat h n x := rfl
end Abs
end GlobalTheory.CompanionTheory.RelInjAbs
namespace GlobalTheory.CompanionTheory.RelInjZ
open Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.RelInjAbs
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z}
  {D : E.LineData Y} {d : ℕ}
def covO (B : Blow q i π D d) : Option B.ι → Z.Opens := fun o => o.elim B.U B.V
end GlobalTheory.CompanionTheory.RelInjZ


