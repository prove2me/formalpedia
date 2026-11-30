-- Prove2me | Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
-- name    : QseriesFormalization_Ch10_ShintaniSector
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T19:20:25.510686+00:00
-- url     : https://prove2.me/theorems/ce0f74f1-af83-5701-91c7-f047e5286d1d
-- title:
--   Ch10 Shintani Sector
-- statement:
--   Definitions and structural lemmas for Ch10 Shintani Sector, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ShintaniSector.lean

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_11.hex_38.Def_QseriesFormalization_Ch10_EmbeddingSigns
import Mathlib.Data.ZMod.Basic
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def detPhi (u v : PhiInt) : Int := u.a * v.b - u.b * v.a
def shB0 : PhiInt := PhiInt.mk (-1) 2
def shB1 : PhiInt := PhiInt.mk 1 3
def shB2 : PhiInt := PhiInt.mk 4 7
def shB3 : PhiInt := PhiInt.mk 11 18
def InConeBetween (left right x : PhiInt) : Prop :=
  0 ≤ detPhi left x ∧ 0 < detPhi x right
def InSector0 (x : PhiInt) : Prop := InConeBetween shB0 shB1 x
def InSector1 (x : PhiInt) : Prop := InConeBetween shB1 shB2 x
def InSector2 (x : PhiInt) : Prop := InConeBetween shB2 shB3 x
def InSector (δ : ZMod 3) (x : PhiInt) : Prop :=
  if δ = 0 then InSector0 x else if δ = 1 then InSector1 x else InSector2 x
structure SectorCert (x : PhiInt) where
  δ : ZMod 3
end Ch10
end QseriesFormalization


