-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisJRat.dg_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:50:23.699008+00:00
-- url     : https://prove2.me/submissions/925e233c-e34f-45ba-b60a-0bb82b618145

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.RgEisJRat
theorem _root_.solution (x : Rˣ) : ((dg ι x : GL (ι ⊕ ι) R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R) =
    Matrix.diagonal (Sum.elim (fun _ => 1) fun _ => (x : R)) := rfl
end GlobalTheory.CompanionTheory.RgEisJRat
