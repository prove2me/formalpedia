-- Prove2me | Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
-- name    : SquareMaximality_Staged
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T15:12:57.682607+00:00
-- url     : https://prove2.me/theorems/60f03fb1-c4c7-5dc7-a09f-fa3e46c62639
-- title:
--   Staged
-- statement:
--   Definitions and structural lemmas for Staged, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Staged.lean

import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Theorems.hex_6c.hex_47.Thm_SquareMaximality_Boundary_ManuscriptHullInputs_toCanonicalHullInputs
import Theorems.hex_66.hex_bc.Thm_SquareMaximality_ClosedWalk_hasSum_evenClosedWordTerm
import Theorems.hex_c5.hex_02.Thm_SquareMaximality_Rectangle_Entropy_kernelIntegral_eq_squareLatticeEntropy
import Theorems.hex_ce.hex_2e.Thm_SquareMaximality_Rectangle_SharpTrapezoid_sharpTrapezoidFormula
import Theorems.hex_59.hex_f5.Thm_SquareMaximality_Rectangle_Spectral_rectangularSpectralCofactor

set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
structure StagedEqualityInputs (κ : ℝ) : Type where
  rectangle : Rectangle.Kernel.Inputs κ
  hull : Boundary.CanonicalHullInputs κ
namespace StagedEqualityInputs
variable {κ : ℝ}
end StagedEqualityInputs
structure PaperStagedInputs : Type where
  rectangleMatrixTree : RectangleCofactorInput
  multigraphMatrixTree : LabeledMultigraphCofactorInput.{0, 0}
  hull : Boundary.ManuscriptHullInputs squareLatticeEntropy
namespace PaperStagedInputs
noncomputable def toStagedEqualityInputs (h : PaperStagedInputs) :
    StagedEqualityInputs squareLatticeEntropy where
  rectangle := Rectangle.Trapezoid.DeterminantalInputs.toSquareLatticeEntropyInputs
    (Rectangle.ProductInputs.determinantalInputs h.rectangleMatrixTree
      (Rectangle.Spectral.rectangularSpectralCofactor h.rectangleMatrixTree))
      Rectangle.Entropy.kernelIntegral_eq_squareLatticeEntropy
      Rectangle.SharpTrapezoid.sharpTrapezoidFormula
  hull := h.hull.toCanonicalHullInputs h.multigraphMatrixTree
    ClosedWalk.hasSum_evenClosedWordTerm
end PaperStagedInputs
end SquareMaximality


