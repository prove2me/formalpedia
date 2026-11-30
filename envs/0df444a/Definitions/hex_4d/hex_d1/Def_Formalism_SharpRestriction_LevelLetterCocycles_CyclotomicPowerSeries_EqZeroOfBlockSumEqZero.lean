-- Prove2me | Definitions.hex_4d.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EqZeroOfBlockSumEqZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T19:48:33.198019+00:00
-- url     : https://prove2.me/theorems/4dd1241d-0433-401d-96aa-ea42e5433194
-- title:
--   Eq Zero Of Block Sum Eq Zero
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Block Sum Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/EqZeroOfBlockSumEqZero.lean

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LevelStatements.Lv
open PowerSeries
section Ln03DescendDvd
variable {O : Type} [CommRing O]
def powerSeriesBlockSum (ι : PowerSeries O →ₐ[O] PowerSeries O) (m : ℕ) (b : Fin m → PowerSeries O) :
    PowerSeries O :=
  ∑ i : Fin m, X ^ (i : ℕ) * ι (b i)
def powerSeriesBlockSplit (m : ℕ) (g : ℕ → O) : Fin m → PowerSeries O :=
  fun i => PowerSeries.mk fun j => g (m * j + i)
def blockInverse (ι : PowerSeries O →ₐ[O] PowerSeries O) (m : ℕ) (wi : O) (f : PowerSeries O)
    (n : ℕ) : O :=
  wi ^ (n / m) * (coeff n f - coeff n (powerSeriesBlockSum ι m (powerSeriesBlockSplit m fun n' =>
    if _h : n' < n then blockInverse ι m wi f n' else 0)))
termination_by n
end Ln03DescendDvd
end LevelStatements.Lv


