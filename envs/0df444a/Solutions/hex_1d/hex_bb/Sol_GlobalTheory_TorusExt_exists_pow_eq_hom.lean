-- Prove2me | solution 1 for GlobalTheory.TorusExt.exists_pow_eq_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:39.133523+00:00
-- url     : https://prove2.me/submissions/fa274c37-79b4-4b5a-851f-d2c1385a4ce7

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X U : Type} [AddCommGroup X] [CommGroup U]
namespace GlobalTheory.TorusExt
theorem _root_.solution [Module.Free ℤ X] {F : Type} [Field F] [IsAlgClosed F] {n : ℕ} (hn : n ≠ 0)
    (t : Multiplicative X →* Fˣ) : ∃ s : Multiplicative X →* Fˣ, s ^ n = t := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (powMonoidHom n : Fˣ →* Fˣ).toAdditive.toIntLinearMap
    t.toAdditiveRight.toIntLinearMap fun x => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((x.toMul : Fˣ) : F) (Nat.pos_of_ne_zero hn)
      have h0 : z ≠ 0 := by
        rintro rfl
        rw [zero_pow hn] at hz
        exact x.toMul.ne_zero hz.symm
      exact ⟨Additive.ofMul (Units.mk0 z h0), Additive.toMul.injective (Units.ext hz)⟩
  exact ⟨σ.toAddMonoidHom.toMultiplicativeLeft, MonoidHom.ext fun x =>
    congrArg Additive.toMul (LinearMap.congr_fun hσ x.toAdd)⟩
end GlobalTheory.TorusExt
