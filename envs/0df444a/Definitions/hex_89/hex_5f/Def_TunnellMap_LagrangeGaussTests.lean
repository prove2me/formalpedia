-- Prove2me | Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
-- name    : TunnellMap_LagrangeGaussTests
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:48:15.02105+00:00
-- url     : https://prove2.me/theorems/895f3bb7-4efa-5784-a62e-ac6947cee9e9
-- title:
--   Lagrange Gauss Tests
-- statement:
--   Definitions and structural lemmas for Lagrange Gauss Tests, from Aakash Gurung (GrgAakash/tunnell-two-to-one-map; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Two-to-one executable map between Tunnell representation sets development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
set_option autoImplicit true
namespace TunnellMap
namespace LagrangeGaussTests
def check (name : String) (b : Bool) : IO Unit :=
  unless b do throw (IO.userError ("Lagrange-Gauss regression test failed: " ++ name))
def runLagrangeGaussTests : IO Unit := do
  check "positive 1/2 tie rounds toward zero" (nearestQuot 1 2 == 0)
  check "negative -1/2 tie rounds toward zero" (nearestQuot (-1) 2 == 0)
  check "positive 3/2 tie rounds toward zero" (nearestQuot 3 2 == 1)
  check "negative -3/2 tie rounds toward zero" (nearestQuot (-3) 2 == -1)
  check "positive non-tie 0.6" (nearestQuot 3 5 == 1)
  check "positive non-tie 0.4" (nearestQuot 2 5 == 0)
  check "negative non-tie -0.6" (nearestQuot (-3) 5 == -1)
  check "negative non-tie -0.4" (nearestQuot (-2) 5 == 0)
  check "vector-level positive tie" (lgQuot ⟨1, 1, 0⟩ ⟨1, 0, 0⟩ == 0)
  check "vector-level negative tie" (lgQuot ⟨1, 1, 0⟩ ⟨-1, 0, 0⟩ == 0)
  check "vector-level positive non-tie" (lgQuot ⟨1, 2, 0⟩ ⟨1, 1, 0⟩ == 1)
  check "vector-level negative non-tie" (lgQuot ⟨1, 2, 0⟩ ⟨-1, -1, 0⟩ == -1)
  check "equal-norm lexicographic selection"
    (decide (lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ = (⟨0, 1, 0⟩, ⟨-1, 0, 0⟩)))
  check "equal-norm selection preserves the cross product"
    (decide (cross (lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).1
        (lgReduce ⟨1, 0, 0⟩ ⟨0, 1, 0⟩).2 = cross ⟨1, 0, 0⟩ ⟨0, 1, 0⟩))
  check "equal-norm case reached through the loop"
    (decide (lgReduce ⟨2, 0, 0⟩ ⟨1, 1, 0⟩ = (⟨1, -1, 0⟩, ⟨1, 1, 0⟩)))
  IO.println ("Lagrange-Gauss conventions: all regression tests passed")
end LagrangeGaussTests
end TunnellMap


