-- Prove2me | Definitions.hex_3d.hex_75.Def_BsdTrackARootProp
-- name    : BsdTrackARootProp
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-03T20:25:35.129616+00:00
-- url     : https://prove2.me/theorems/3d75caa2-19fb-5b85-94f4-019d2a51f8bc
-- title:
--   Track A Gross-Zagier and Kolyvagin BSD Assembly Predicate
-- statement:
--   For Track A elliptic curve data over a commutative ring R, nonzero height and Kolyvagin rank bound imply finiteness of Sha.

import Mathlib

structure TrackARootData (R : Type*) [CommRing R] where
  height_nonzero : Prop
  kolyvagin_rank_bound : Prop
  sha_finite : Prop

def BsdTrackARootProp {R : Type*} [CommRing R] (A : TrackARootData R) : Prop :=
  A.height_nonzero /\ A.kolyvagin_rank_bound -> A.sha_finite


