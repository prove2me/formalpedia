-- Prove2me | Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
-- name    : Formalism_LocalToGlobal_HermitianColumns_ColsHerm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:56:26.612453+00:00
-- url     : https://prove2.me/theorems/f13c0fbd-1ee3-5f80-8427-9d48369ace20
-- title:
--   Cols Herm
-- statement:
--   Definitions and structural lemmas for Cols Herm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/ColsHerm.lean

import Definitions.hex_d3.hex_a3.Def_Formalism_LocalToGlobal_HermitianColumns_CompletionIntegersIff
import Definitions.hex_53.hex_ec.Def_Formalism_LocalToGlobal_HermitianColumns_Lev0Tied
import Definitions.hex_6b.hex_56.Def_Formalism_LocalToGlobal_HermitianColumns_ClsNonempty
import Definitions.hex_15.hex_d2.Def_Formalism_LocalToGlobal_HermitianColumns_ZeroPointScaledByCharacter
import Definitions.hex_ad.hex_93.Def_Formalism_LocalToGlobal_HermitianColumns_StepLevelQ
import Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def GTied (D : D7) (H : HermTied D) : Type :=
  ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    GLevTie (H.lev0 u) (D.gat u w hg)
structure FullTied (D : D7) extends AllTied D where
  levelZeroCompatibility : Lev0Tied D base.toHermCols atT
  g : GTied D base
  ad : AdTied D base.toHermCols atT
  cof : CofTied D base.toHermCols atT
  piG : PiGConst D base.toHermCols atT levelZeroCompatibility
  stabMap : StabMapTied D base.toHermCols atT
  fvI : FvStepTied D base.toHermCols atT
  relDet : RelativeDeterminantCompatible D base
  std : StdTied D
  vpos : PositiveVolumeCompatible D
  baseL : BaseTied D base.toHermCols atT
structure ColsHerm (D : D7) where
  base : HermCols D
  atT : ∀ u, AtT D u (base.vT u) (base.Fv u)
  levelZeroCompatibility : Lev0Tied D base atT
  ad : AdTied D base atT
  cof : CofTied D base atT
  piG : PiGConst D base atT levelZeroCompatibility
  stabMap : StabMapTied D base atT
  fvI : FvStepTied D base atT
  std : StdTied D
  baseL : BaseTied D base atT
def FullTied.cols {D : D7} (X : FullTied D) : ColsHerm D where
  base := X.base.toHermCols
  atT := X.atT
  levelZeroCompatibility := X.levelZeroCompatibility
  ad := X.ad
  cof := X.cof
  piG := X.piG
  stabMap := X.stabMap
  fvI := X.fvI
  std := X.std
  baseL := X.baseL
end Formalism.L2.Herm
end


