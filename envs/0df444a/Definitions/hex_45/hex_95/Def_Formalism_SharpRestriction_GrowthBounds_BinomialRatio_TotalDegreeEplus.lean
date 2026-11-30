-- Prove2me | Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T08:53:29.349049+00:00
-- url     : https://prove2.me/theorems/4595aef3-d0ec-4d07-8a11-823a6bf79ba0
-- title:
--   Total Degree Eplus
-- statement:
--   Definitions and structural lemmas for Total Degree Eplus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TotalDegreeEplus.lean

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
section Val
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Val
section Deg
variable {O : Type} [CommRing O] [IsDomain O] {N r : ℕ}
def degBound (D : BlockData N) : ℕ :=
  (∑ i, D.LL.deg (D.letterAt (D.T.pos i)) * 2) + D.B * 2 + (∑ i, D.T.z i) + D.zPlus + (∑ a, D.LL.deg a) + D.B
end Deg
section Seg
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {s : ℕ}
def Vb (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p r : ℕ) [NeZero r] (S : SegData s)
    (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ) (b : SegBlock s r) :
    Submodule (KK O) (MvPolynomial (BVar (2 * s + 1) r S.t) (KK O)) :=
  let L : Submodule O (MvPolynomial (BVar (2 * s + 1) r S.t) (KK O)) :=
    (blockData p S aTop aPlus m b).SSZ O (r := r)
  Submodule.span (KK O) (L : Set (MvPolynomial (BVar (2 * s + 1) r S.t) (KK O)))
end Seg
end Formalism.MainNotions.ColumnSystems.Pf


