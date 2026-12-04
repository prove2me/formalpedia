-- Prove2me | solution 1 for BirkhoffGlobalSection.equivariant_contactomorphism_smooth_isotopy
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @arleee
-- created : 2026-12-04T04:57:01.79177+00:00
-- url     : https://prove2.me/submissions/c0a6acf4-094b-40fd-a5af-7b574e9045c3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_b4.hex_85.Def_BirkhoffGlobalSection_SphereContact
import Definitions.hex_ea.hex_95.Def_BirkhoffGlobalSection_SphereDiffeoIsotopy
import Theorems.hex_43.hex_c6.Thm_BirkhoffGlobalSection_equivariant_diffeomorphism_smooth_isotopy

open scoped ContDiff

open BirkhoffGlobalSection in
theorem solution
    (F : EquivariantSphereContactomorphism) :
    ∃ Gto : ℝ → Phase → Phase,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ unitThreeSphere,
        ContDiffAt ℝ ∞ (fun p : ℝ × Phase => Gto p.1 p.2) (t, y))
      ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Set.MapsTo (Gto t) unitThreeSphere unitThreeSphere)
      ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ unitThreeSphere,
        Gto t (-y) = -Gto t y)
      ∧ (∀ y ∈ unitThreeSphere, Gto 0 y = y)
      ∧ (∀ y ∈ unitThreeSphere, Gto 1 y = F.toFun y) := by
  obtain ⟨H⟩ := equivariant_diffeomorphism_smooth_isotopy F
  exact ⟨fun t => (H.slice t).toFun,
    H.smooth,
    fun t _ => (H.slice t).maps_sphere,
    fun t _ y hy => (H.slice t).antipodal y hy,
    H.start,
    H.finish⟩
