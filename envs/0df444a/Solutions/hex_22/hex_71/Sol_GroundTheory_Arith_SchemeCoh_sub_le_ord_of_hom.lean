-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.sub_le_ord_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:37:45.609999+00:00
-- url     : https://prove2.me/submissions/f7758cb2-bb19-494c-bf0c-e259462073a8

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
import Theorems.hex_78.hex_4c.Thm_GroundTheory_Arith_SchemeCoh_neg_le_ord_of_mem
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Arith_SchemeCoh_ord_inv_units
import Theorems.hex_ea.hex_2f.Thm_GroundTheory_Arith_SchemeCoh_WeilDivisor_exists_local_equation
import Theorems.hex_88.hex_7f.Thm_GroundTheory_Arith_SchemeCoh_principalDivisor_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {D E : WeilDivisor X} (φ : divisorSheaf D ⟶ divisorSheaf E)
    {c : X.functionField} (hc0 : c ≠ 0)
    (hc : ∀ (V : (Opens X)ᵒᵖ) (f : divisorSections D V.unop) (y : V.unop),
      ((φ.val.app V).hom f : divisorSections E V.unop).1 y = f.1 y * c)
    (Z : PrimeDivisor X) : D Z - E Z ≤ Z.ord c := by
  obtain ⟨U, g, hZU, hg⟩ := WeilDivisor.exists_local_equation D Z.point
  have hg' : ∀ Z : PrimeDivisor X, Z.point ∈ U → Z.ord (g : X.functionField) = D Z :=
    fun Z hZ => (principalDivisor_apply g Z).symm.trans (hg Z hZ)
  set s := localBasis D U g hg'
  let m : divisorSections E U := (φ.val.app (op U)).hom s
  have hval : m.1 ⟨Z.point, hZU⟩ = s.1 ⟨Z.point, hZU⟩ * c := hc (op U) s ⟨Z.point, hZU⟩
  have hs0 : s.1 ⟨Z.point, hZU⟩ ≠ 0 := Units.ne_zero g⁻¹
  have hne : m.1 ⟨Z.point, hZU⟩ ≠ 0 := by
    rw [hval]
    exact mul_ne_zero hs0 hc0
  have h := neg_le_ord_of_mem E m Z hZU hne
  rw [hval] at h
  change -E Z ≤ Z.ord (((g⁻¹ : (X.functionField)ˣ) : X.functionField) * c) at h
  rw [Z.ord_mul (Units.ne_zero _) hc0, ord_inv_units, hg' Z hZU] at h
  omega
end GroundTheory.Arith.SchemeCoh
