-- Prove2me | solution 1 for UpperTheory.V.Odd.lenPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:36:12.852318+00:00
-- url     : https://prove2.me/submissions/e340a878-e92d-45d2-ae88-93e21bd64c45

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_f8.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_LenComp
import Definitions.hex_81.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_LenPow
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7d.hex_1c.Thm_UpperTheory_V_B5_InPow_zero
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_15.hex_49.Thm_UpperTheory_V_Base_lenComp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
private theorem length_ker_pow_le (R X : Type) [CommRing R] [AddCommGroup X] [Module R X]
    (f : Module.End R X) (r : ℕ) :
    Module.length R (LinearMap.ker (f ^ r)) ≤ r * Module.length R (LinearMap.ker f) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, nonpos_iff_eq_zero]
    rw [Module.length_eq_zero_iff]
    refine ⟨fun x y => Subtype.ext ?_⟩
    have hx := LinearMap.mem_ker.mp x.2
    have hy := LinearMap.mem_ker.mp y.2
    simp only [pow_zero, Module.End.one_apply] at hx hy
    rw [hx, hy]
  | succ n ih =>
    rw [pow_succ]
    refine ((UpperTheory.V.Base.lenComp R X (f ^ n) f).1).trans ?_
    calc Module.length R (LinearMap.ker (f ^ n)) + Module.length R (LinearMap.ker f)
        ≤ n * Module.length R (LinearMap.ker f) + Module.length R (LinearMap.ker f) := by
          gcongr
      _ = ((n + 1 : ℕ) : ℕ∞) * Module.length R (LinearMap.ker f) := by
          push_cast; rw [add_mul, one_mul]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd
namespace UpperTheory.V.Odd
theorem _root_.solution :
    ∀ (R X : Type) [CommRing R] [AddCommGroup X] [Module R X] (P : Submodule R X) (a : R) (r : ℕ), (∀ x ∈ P, a ^ r • x = 0) → Module.length R P ≤ r * Module.length R (Submodule.torsionBy R X a) := by
  intro R X _ _ _ P a r hP
  let f : Module.End R X := a • (1 : Module.End R X)
  have hker : LinearMap.ker f = Submodule.torsionBy R X a := by
    ext x
    simp [f, Submodule.mem_torsionBy_iff]
  have hpow : ∀ x : X, (f ^ r) x = a ^ r • x := by
    intro x
    simp [f, smul_pow]
  have hle : P ≤ LinearMap.ker (f ^ r) := by
    intro x hx
    rw [LinearMap.mem_ker, hpow]
    exact hP x hx
  calc Module.length R P ≤ Module.length R (LinearMap.ker (f ^ r)) :=
        Module.length_le_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    _ ≤ r * Module.length R (LinearMap.ker f) := length_ker_pow_le R X f r
    _ = r * Module.length R (Submodule.torsionBy R X a) := by rw [hker]
end UpperTheory.V.Odd
