-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.FinSurj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:11:02.158324+00:00
-- url     : https://prove2.me/submissions/04837dd3-d24b-4ab8-aa98-d5007217c56d

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_3c.hex_fe.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (h1 : PNBasic) (hA : FSAffine) (hD : FSDense) : FinSurj := by
  intro k _ X _ p hp N d ι π v w hι hπ cv cw hlin hx hind
  have hsep : IsSeparated (PNto k d) := (h1 k d).2.1
  have : IsProper (π ≫ PNto k d) := by rw [hπ]; exact hp
  have : IsProper π := IsProper.of_comp π (PNto k d)
  have : IsAffineHom π := hA k p N d ι π v w hι cv cw hlin hx
  have : IsDominant π := hD k p d π w cw hind
  refine ⟨IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩, ?_⟩
  exact surjective_of_isDominant_of_isClosed_range π (π.isClosedMap.isClosed_range)
end LateralTheory.EtaleTrace.Cov
