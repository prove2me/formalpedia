-- Prove2me | Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:13:44.963344+00:00
-- url     : https://prove2.me/theorems/5ef026c4-43e4-5dc0-99d4-8bda3287dd61
-- title:
--   Means Pf
-- statement:
--   Definitions and structural lemmas for Means Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace IxMeans
structure MeansPack (Tau ι : Type) [Fintype Tau] [Fintype ι] where

  N : ℕ

  f : ℕ

  T : ℕ

  D : ℕ

  jp : ℕ

  m : ℕ

  nc : ℕ

  u : Tau → Fin N → ℝ

  u1 : Tau → Fin N → ℝ

  up : Tau → Fin N → ℝ

  c0 : ℝ

  b : ℝ

  rd : ℝ

  x : ℝ

  Lp : ℝ

  h0 : ℝ

  fourthRootConstant : ℝ

  sl : ι → ℝ

  e : ℕ →₀ ℝ

  SB : Finset ℕ

  cpp : ℕ → ℝ

  vdd : ℕ → ℝ

  Pinf : ℝ

  PPe : ℝ

  XW : ℝ
def C7 : ℝ := 40
def Cn : ℝ := 2
def Ce : ℝ := 200
namespace MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)
def nrm (v : Tau → Fin P.N → ℝ) : ℝ := ∑ τ, ∑ i, |v τ i|
def U : ℝ := P.nrm P.u
def U1 : ℝ := P.nrm P.u1
def Up : ℝ := P.nrm P.up
def spread : ℝ := ∑ τ, ((⨆ i, P.up τ i) - ⨅ i, P.up τ i)
def E0 : ℝ := (P.f : ℝ) * P.N * (P.c0 + 4 * P.N)
def L : ℝ := Real.log P.b
def LL0 : ℝ := Real.log (P.b * P.rd) * Real.log (Real.log P.x) + |P.Lp| + Real.log P.x
def indexMeanConstant : ℝ := 100 + 9 * |P.fourthRootConstant|
def CT2 : ℝ := 7 + (|P.fourthRootConstant + Real.log (2 * Real.pi)| + 3 / 2) / Real.log 128
def X : ℝ := P.indexMeanConstant * P.LL0 * P.Up
def H : ℝ := (⨆ τ, ⨆ i, |P.up τ i|) / (P.h0 / (4 * P.T))
def B0 : ℝ := 4 * P.f * (P.N : ℝ) ^ 2 * (1 + P.H)
def Pa : ℝ := 9 / 2 * P.f * P.N * P.m + 3 / 2 * P.f * (P.N : ℝ) ^ 2 + 6 * Cn * P.f * P.m * (P.nc + 1)
def ap (p : ℕ) : ℝ := if p ∈ P.SB then (P.cpp p + C7 * P.vdd p) * (P.Up + P.Pa) else 0
def cinf : ℝ := (1 * P.U1 + 6 * P.Pinf) / 2
def Sp : Finset ℕ := P.e.support ∪ P.SB
def cc : ℝ := ∑ p ∈ P.Sp, (P.e p + P.ap p) * Real.log p + P.cinf
def Qcc : ℝ := P.PPe + P.XW + 104 * P.L * P.Pa + 3 * P.Pinf
def mean : ℝ := (∑ c, P.sl c) / (Fintype.card ι : ℝ)
def IntermediateScaleBounds : Prop := ((P.T : ℝ) + P.D + 1) * P.U1 ≤ P.U + P.E0 ∧ P.Up ≤ P.U1
def HeightGapBound : Prop := P.H ≤ 8 * P.b / P.h0
def SpreadBoundVariant : Prop := (P.jp : ℝ) * P.spread ≤ 6 * P.Up
def I6 : Prop := ∑ p ∈ P.e.support, P.e p * Real.log p ≤ Ce * P.LL0 * P.U1 + P.PPe + P.XW
def I7 : Prop := -(P.CT2 * ((Real.log (P.B0 * P.rd) + |P.Lp|) * P.Up + P.jp * P.spread)) ≤ P.mean
def PrimeSum : Prop := ∑ p ∈ P.SB, (P.cpp p + C7 * P.vdd p) * Real.log p ≤ 104 * P.L
end MeansPack
structure Rows {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι) : Prop where
  hb : 0 < P.b
  hL : 1 ≤ P.L
  hrd : 1 ≤ P.rd
  hx : 1 ≤ P.x
  hllx : 1 ≤ Real.log (Real.log P.x)
  hf : 1 ≤ P.f
  hN : 1 ≤ P.N
  hh0 : 32 * (P.f : ℝ) * (P.N : ℝ) ^ 2 ≤ P.h0
  hSZ2 : 4 * (P.f : ℝ) * (P.N : ℝ) ^ 2 ≤ P.b
namespace MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)
end MeansPack
end IxMeans


