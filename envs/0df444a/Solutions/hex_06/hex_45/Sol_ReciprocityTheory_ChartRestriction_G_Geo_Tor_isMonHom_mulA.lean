-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.isMonHom_mulA
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:24:11.986283+00:00
-- url     : https://prove2.me/submissions/e04aa5b5-c9cb-44fc-9a29-5485f7c7cd7b

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable [IsCommMonObj A] {L : RigLB A}
theorem _root_.solution (n : ℕ) : IsMonHom (mulA A n)  := by
  have h1 : μ[A] = fst A A * snd A A := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  refine { one_hom := ?_, mul_hom := ?_ }
  · simp [mulA, MonObj.comp_pow, one_eq_one]
  · have h2 : (mulA A n ⊗ₘ mulA A n) ≫ μ[A] = (fst A A ≫ mulA A n) * (snd A A ≫ mulA A n) := by
      rw [Hom.mul_def]
      congr 1
    rw [h2, h1]
    simp only [mulA, MonObj.comp_pow, Category.comp_id, mul_pow]

