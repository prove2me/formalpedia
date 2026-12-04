-- Prove2me | Definitions.hex_49.hex_76.Def_RhAdelicStrongApproxProp
-- name    : RhAdelicStrongApproxProp
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-03T20:21:53.443035+00:00
-- url     : https://prove2.me/theorems/49760b80-ccc4-541e-a8d6-44e1b84574a9
-- title:
--   Adelic Strong Approximation and Weil Oscillator Convergence
-- statement:
--   For positive finite-place count and lattice rank, adelic strong approximation and Weil theta-lift convergence hold jointly.

def RhAdelicStrongApproxProp (finitePlaces latticeRank : Nat) (strongApprox thetaConv : Prop) : Prop := finitePlaces > 0 /\ latticeRank > 0 /\ strongApprox /\ thetaConv


