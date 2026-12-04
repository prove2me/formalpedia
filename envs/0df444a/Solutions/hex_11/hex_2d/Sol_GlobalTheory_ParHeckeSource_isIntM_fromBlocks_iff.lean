-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.isIntM_fromBlocks_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:29:51.635274+00:00
-- url     : https://prove2.me/submissions/323d6e4d-3594-4dcd-aa3e-a8f2b52a8540

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k]
namespace GlobalTheory.ParHeckeSource
theorem _root_.solution {a b c d : Type} {P : Matrix a c k} {Q : Matrix a d k} {R : Matrix b c k}
    {S : Matrix b d k} : IsIntM (fromBlocks P Q R S) ↔ IsIntM P ∧ IsIntM Q ∧ IsIntM R ∧ IsIntM S := by
  constructor
  · intro h
    exact ⟨fun i j => h (.inl i) (.inl j), fun i j => h (.inl i) (.inr j), fun i j => h (.inr i) (.inl j),
      fun i j => h (.inr i) (.inr j)⟩
  · rintro ⟨h1, h2, h3, h4⟩ (i | i) (j | j)
    exacts [h1 i j, h2 i j, h3 i j, h4 i j]
end GlobalTheory.ParHeckeSource
