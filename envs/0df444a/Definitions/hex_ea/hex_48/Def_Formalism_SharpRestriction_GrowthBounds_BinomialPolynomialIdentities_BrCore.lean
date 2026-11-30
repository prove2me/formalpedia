-- Prove2me | Definitions.hex_ea.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BrCore
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BrCore
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:15:38.69158+00:00
-- url     : https://prove2.me/theorems/ea4887e5-a4a1-4cdb-a37f-2ba2896af4df
-- title:
--   Br Core
-- statement:
--   Definitions and structural lemmas for Br Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/BrCore.lean

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ff.hex_e1.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_FinalA
import Definitions.hex_3b.hex_54.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_RationalBitableauLatticeStatement
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.ColumnFamilies
section B1
end B1
section B2
end B2
section B9
end B9
section lowerOffDiagonalCoeff
end lowerOffDiagonalCoeff
section Mod
def br_toC {n : ℕ} (M : Formalism.MainNotions.CovariantDegrees.GLMod n) : Formalism.InvariantFactorPaths.ColumnFamilies.GLMod n :=
  { ι := M.ι, fi := M.fi, de := M.de, A := M.A, mul := M.mul, one := M.one }
def br_cfToC {n : ℕ} [NeZero n] {M : Formalism.MainNotions.CovariantDegrees.GLMod n} (CF : Formalism.MainNotions.CovariantDegrees.ColFam M) :
    Formalism.InvariantFactorPaths.ColumnFamilies.ColFam (br_toC M) :=
  { J := CF.J, fJ := CF.fJ, dJ := CF.dJ, mu := CF.mu, dom := CF.dom, ph := CF.ph, equiv := CF.equiv,
    indepP := CF.indepP, indepQ := CF.indepQ, rank := CF.rank }
def br_cfOfC {n : ℕ} [NeZero n] {M : Formalism.MainNotions.CovariantDegrees.GLMod n} (CF : Formalism.InvariantFactorPaths.ColumnFamilies.ColFam (br_toC M)) :
    Formalism.MainNotions.CovariantDegrees.ColFam M :=
  { J := CF.J, fJ := CF.fJ, dJ := CF.dJ, mu := CF.mu, dom := CF.dom, ph := CF.ph, equiv := CF.equiv,
    indepP := CF.indepP, indepQ := CF.indepQ, rank := CF.rank }
end Mod
section B6
end B6
end Formalism.MainNotions.G.ColumnFamilies


