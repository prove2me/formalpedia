-- Prove2me | solution 1 for GlobalTheory.SheafPull.injective_push
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:24.811897+00:00
-- url     : https://prove2.me/submissions/f9b34f25-4fbf-4a17-a5c7-1893792fc342

import Mathlib

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits TopologicalSpace

theorem solution {X Y : TopCat.{u}} (f : Y ⟶ X)
    (I : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) [Injective I] :
    Injective (((Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj I) := by
  letI : ((Opens.map f).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).IsRightAdjoint :=
    inferInstanceAs (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).IsRightAdjoint
  letI : PreservesFiniteLimits ((Opens.map f).sheafPullback AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)) := by
    apply Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
  exact Injective.injective_of_adjoint
    ((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)) I
