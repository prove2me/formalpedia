-- Prove2me | Definitions.hex_38.hex_24.Def_T69LegacyP6Allocation
-- name    : T69LegacyP6Allocation
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:04:25.250787+00:00
-- url     : https://prove2.me/theorems/3824032b-e1f0-5616-8e98-aaa0be237737
-- title:
--   Finite model of genuine P₆ insertion words and weighted marginals
-- statement:
--   Defines four frozen stage-4/5 prefixes, ten stage-6 heads and their four groups, the exact prefix/head genuineness relation from the source, and real-valued law and marginal predicates. Coefficients on incompatible pairs are required to vanish; only the restricted support needed by the frozen stage-4/5 marginals is modeled.
-- source:
--   V3-C07; pn2-four-group-head-adaptive-witness-v3, source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace GenuineP6FourGroup

abbrev Prefix := Fin 4
abbrev Head := Fin 10
abbrev Group := Fin 4

def q00 : Prefix := ⟨0, by decide⟩
def q10 : Prefix := ⟨1, by decide⟩
def q01 : Prefix := ⟨2, by decide⟩
def q11 : Prefix := ⟨3, by decide⟩

def groupA : Group := ⟨0, by decide⟩
def groupB : Group := ⟨1, by decide⟩
def groupC : Group := ⟨2, by decide⟩
def groupD : Group := ⟨3, by decide⟩

/- Head indices: 0=14, 1=25, 2=35, 3=23, 4=15, 5=45, 6=13,
   7=24, 8=12, 9=34; group indices 0=A, 1=B, 2=C, 3=D. -/

/-- The four frozen stage-4/5 prefixes, in the order used by the source. -/
def stage4Is12 (q : Prefix) : Bool := decide (q.val = 0 ∨ q.val = 2)

def stage5Is23 (q : Prefix) : Bool := decide (q.val = 0 ∨ q.val = 1)

def headGroup (e : Head) : Group :=
  if e.val < 3 then groupA
  else if e.val < 6 then groupB
  else if e.val < 8 then groupC
  else groupD

/-- Exact genuine stage-6 availability relation for the frozen four groups. -/
def available (q : Prefix) (e : Head) : Prop :=
  (q.val = 0 ∧ (e.val < 3 ∨ (6 ≤ e.val ∧ e.val < 8))) ∨
  (q.val = 1 ∧ (e.val < 3 ∨ 8 ≤ e.val)) ∨
  (q.val = 2 ∧ (3 ≤ e.val ∧ e.val < 8)) ∨
  (q.val = 3 ∧ ((3 ≤ e.val ∧ e.val < 6) ∨ 8 ≤ e.val))

/-- The source's four stage-4/5 prefixes, with indices q00=0, q10=1,
q01=2, q11=3. -/
def LegalWord := {w : Prefix × Head // available w.1 w.2}

abbrev HeadVector := Head → ℝ
abbrev Law := Prefix → Head → ℝ

def nonnegativeVector (y : HeadVector) : Prop := ∀ e, 0 ≤ y e

def totalOne (y : HeadVector) : Prop := ∑ e : Head, y e = 1

def groupMass (y : HeadVector) (g : Group) : ℝ :=
  ∑ e : Head, if headGroup e = g then y e else 0

def capacityBounded (y : HeadVector) : Prop :=
  ∀ g, groupMass y g ≤ (1 / 2 : ℝ)

def lawNonnegative (w : Law) : Prop := ∀ q e, 0 ≤ w q e

def lawLegal (w : Law) : Prop :=
  ∀ q e, ¬ available q e → w q e = 0

def lawTotalOne (w : Law) : Prop :=
  ∑ q : Prefix, ∑ e : Head, w q e = 1

def stage4Marginal (w : Law) (e12 : ℝ) : Prop :=
  (∑ q : Prefix, if stage4Is12 q then ∑ e : Head, w q e else 0) = e12

def stage5Marginal (w : Law) (e23 : ℝ) : Prop :=
  (∑ q : Prefix, if stage5Is23 q then ∑ e : Head, w q e else 0) = e23

def headMarginal (w : Law) (y : HeadVector) : Prop :=
  ∀ e, (∑ q : Prefix, w q e) = y e

def realizesFrozenStage45 (w : Law) : Prop :=
  stage4Marginal w (1 / 2 : ℝ) ∧ stage5Marginal w (1 / 2 : ℝ)

def GenuineLaw (w : Law) : Prop := lawNonnegative w ∧ lawLegal w ∧ lawTotalOne w

def AdaptiveAllocationStatement : Prop :=
  ∀ y : HeadVector,
    nonnegativeVector y → totalOne y → capacityBounded y →
      ∃ w : Law, GenuineLaw w ∧ realizesFrozenStage45 w ∧ headMarginal w y

end GenuineP6FourGroup


