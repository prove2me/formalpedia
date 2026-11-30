-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KL.chi_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:09:14.383807+00:00
-- url     : https://prove2.me/submissions/46c5a920-e1d8-4cd7-825d-24394ff5852b

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
namespace Formalism.MainNotions.UnusedSlot80.KL
theorem _root_.solution (ell : ℕ) (z : ℤ) :
    ((((chiL W ell)⁻¹ : Oˣ) : O)) ^ (-z).toNat * ((chiL W ell : Oˣ) : O) ^ z.toNat =
      (((W.χΓ W.gam) ^ (z * (PD.p : ℤ) ^ ell) : Oˣ) : O) := by
  have hu : (chiL W ell)⁻¹ ^ (-z).toNat * chiL W ell ^ z.toNat =
      (W.χΓ W.gam) ^ (z * (PD.p : ℤ) ^ ell) := by
    rw [mul_comm z, zpow_mul, ← chiL]
    conv_rhs => rw [← Int.toNat_sub_toNat_neg z]
    rw [zpow_sub, zpow_natCast, zpow_natCast, inv_pow, mul_comm]
  rw [← hu, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
end Formalism.MainNotions.UnusedSlot80.KL
