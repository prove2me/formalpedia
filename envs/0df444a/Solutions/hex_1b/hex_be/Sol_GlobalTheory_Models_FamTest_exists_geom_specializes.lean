-- Prove2me | solution 1 for GlobalTheory.Models.FamTest.exists_geom_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:10:46.643323+00:00
-- url     : https://prove2.me/submissions/5db396da-a520-416a-b8fe-1a8ca825cb23

import Mathlib
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArcBaseExamples
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Theorems.hex_92.hex_40.Thm_GlobalTheory_Models_FamTest_exists_geom
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.FamTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {Xo : ∀ l : Level H, Moduli D l} {n N : ℕ}
variable {S : Scheme.{0}} {s : S ⟶ Sp (RZ H n N)} {t : SAB H S} {lv}
namespace GlobalTheory.Models.FamTest
theorem _root_.solution {X : Scheme.{0}} {R : Type} [CommRing R] [IsDomain R] [CharZero R] (f : X ⟶ Sp R)
    [Flat f] (y : X) : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k) (z : Sp k ⟶ X) (q : Sp k),
      z q ⤳ y := by
  obtain ⟨y', hy', hb⟩ := Flat.generalizingMap f
    (show (⊥ : PrimeSpectrum R) ⤳ f y from (PrimeSpectrum.le_iff_specializes _ _).1 bot_le)
  obtain ⟨k, _, _, z, q, hz⟩ := exists_geom y'
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (z ≫ f)
  have hinj : Function.Injective φ.hom := by
    have e : Spec.map φ q = (⊥ : PrimeSpectrum R) := by
      rw [hφ, Scheme.Hom.comp_apply, hz]; exact hb
    have e' : Ideal.comap φ.hom q.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal e
    rw [RingHom.injective_iff_ker_eq_bot, ← le_bot_iff, ← e']
    exact Ideal.comap_mono bot_le
  exact ⟨k, inferInstance, inferInstance, charZero_of_injective_ringHom (R := R) hinj, z, q, hz ▸ hy'⟩
end GlobalTheory.Models.FamTest
