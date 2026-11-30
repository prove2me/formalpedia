-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.spanSSZ_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:01:33.955898+00:00
-- url     : https://prove2.me/submissions/25e2d87c-f77d-4757-821b-f5fbeed544df

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Theorems.hex_4f.hex_5b.Thm_Formalism_MainNotions_ColumnSystems_Pf_spanSSZ_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {O : Type} [CommRing O] [IsDomain O] {N r : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution [NeZero r] (D : BlockData N) :
    Module.Finite (KK O) (Submodule.span (KK O)
      ((D.SSZ O (r := r) : Submodule O (MvPolynomial (BVar N r D.T.t) (KK O))) :
        Set (MvPolynomial (BVar N r D.T.t) (KK O)))) :=
  Submodule.finiteDimensional_of_le (spanSSZ_le D)
end Formalism.MainNotions.ColumnSystems.Pf
