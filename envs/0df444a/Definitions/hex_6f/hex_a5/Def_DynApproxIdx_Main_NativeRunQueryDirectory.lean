-- Prove2me | Definitions.hex_6f.hex_a5.Def_DynApproxIdx_Main_NativeRunQueryDirectory
-- name    : DynApproxIdx_Main_NativeRunQueryDirectory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T00:29:04.231183+00:00
-- url     : https://prove2.me/theorems/6fa54624-bb9d-5b77-a0fe-dd9273f82011
-- title:
--   Execute the alternating query parse directory loop
-- statement:
--   The native loop selects and executes successive passes until the stored depth bound is reached.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_1f.hex_7a.Def_DynApproxIdx_Main_NativeQueryLevelRoute

namespace DynApproxIdx.Main.NativeRunQueryDirectory
open DynBrooks RangeTree.RAM
open NativeNumericFormation (Pass)

def atRuns (pc : ℕ) := NativeQueryLevelRoute.runsAt pc
def runsEnd (pc : ℕ) (stage : Pass → ℕ → Program) := atRuns pc+(stage .runs (atRuns pc)).length
def atPairs (pc : ℕ) (stage : Pass → ℕ → Program) := runsEnd pc stage+1
def pairsEnd (pc : ℕ) (stage : Pass → ℕ → Program) := atPairs pc stage+(stage .pairs (atPairs pc stage)).length
def endAt (pc : ℕ) (stage : Pass → ℕ → Program) := pairsEnd pc stage+1
def mode (j : ℕ) : Pass := if j%2=0 then .runs else .pairs
def modeAt (pc : ℕ) (stage : Pass → ℕ → Program) : Pass → ℕ
  | .runs => atRuns pc
  | .pairs => atPairs pc stage
def modeEnd (pc : ℕ) (stage : Pass → ℕ → Program) : Pass → ℕ
  | .runs => runsEnd pc stage
  | .pairs => pairsEnd pc stage

def code (pc : ℕ) (stage : Pass → ℕ → Program) : Program :=
  NativeQueryLevelRoute.code pc (atPairs pc stage) (endAt pc stage)++
    (stage .runs (atRuns pc)++([.jmp pc]++(stage .pairs (atPairs pc stage)++[.jmp pc])))

structure Input {w : ℕ} (σ f H pc rate : ℕ) (stage : Pass → ℕ → Program)
    (P : Program) (η : ℕ → BitVec w) (I : ℕ → Config w → Prop) : Prop where
  room : 128 ≤ f ∧ f+26 < cap σ ∧ H < cap σ ∧ 2 ≤ w ∧
    8*(NativeQueryLevelRoute.prepare.degree+1)*Nat.clog 2 (σ+3) ≤ w
  counters : ∀j ≤ H,∀s,I j s →
    (s.mem 63).toNat=f ∧ (s.mem (f+24)).toNat=j ∧ (s.mem (f+25)).toNat=H
  preserve : ∀j ≤ H,∀s d,I j s → d.input=s.input → d.output=s.output → d.coinPos=s.coinPos →
    (∀i,Outside 64 i → i∉NativeQueryLevelRoute.regs → d.mem i=s.mem i) → I j d
  advance : ∀j < H,∀s,I j s → s.pc=modeAt pc stage (mode j) →
    At P (modeAt pc stage (mode j)) (stage (mode j) (modeAt pc stage (mode j))) →
    ∃ (cost : ℕ),cost ≤ rate ∧ let d:=run P η s cost
      d.pc=modeEnd pc stage (mode j) ∧ I (j+1) d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i<cost,¬IsCompleted P (run P η s i)

def allowance (H j rate : ℕ) := (H-j)*(NativeQueryLevelRoute.allowance+rate+1)+NativeQueryLevelRoute.allowance

def Spec : Prop :=
  ∀ (σ w f H j pc rate : ℕ) (stage : Pass → ℕ → Program)
    (P : Program) (η : ℕ → BitVec w) (I : ℕ → Config w → Prop) (s : Config w),
      Input σ f H pc rate stage P η I → At P pc (code pc stage) → j ≤ H → I j s → s.pc=pc →
      ∃ (cost : ℕ),cost ≤ allowance H j rate ∧ let d:=run P η s cost
        d.pc=endAt pc stage ∧ I H d ∧ d.input=s.input ∧ d.output=s.output ∧
        (∀i < cost,¬IsCompleted P (run P η s i)) ∧ ∀i ≤ cost,usedCells (run P η s i)≤usedCells s+cost
end DynApproxIdx.Main.NativeRunQueryDirectory


