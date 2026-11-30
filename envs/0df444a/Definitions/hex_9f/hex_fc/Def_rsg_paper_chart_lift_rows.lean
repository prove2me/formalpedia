-- Prove2me | Definitions.hex_9f.hex_fc.Def_rsg_paper_chart_lift_rows
-- name    : rsg_paper_chart_lift_rows
-- status  : Definition
-- author  : @sirawit
-- created : 2026-11-30T06:33:25.218212+00:00
-- url     : https://prove2.me/theorems/9ffcc254-6559-5273-baa2-a43ffe8e60cc
-- title:
--   Linear equation rows for affine-chart lifts
-- statement:
--   This module defines the typed variables and linear equation rows for lift verification in the proof of Theorem 5.3. The rows specify graph transport, the lift at zero, closure under position shifts, edge involutions and their endpoint values.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon preprint 2611.01261v2, https://hexagonmath.org/2611.01261v2, Theorem 5.3 and its proof.

import Definitions.hex_74.hex_e2.Def_rsg_paper_chart_semantics
import Mathlib
import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_ca.hex_2d.Def_rsg_paper_vig_strip
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Tactic.LinearCombination
import Definitions.hex_23.hex_69.Def_rsg_paper_eig_bipartite_lift
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace

section

set_option autoImplicit false

namespace RSGPaper.EIGBinaryAddress

theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem number_lt : ∀ (n : ℕ) (bits : Fin n → Bool), number n bits < 2 ^ n := by
  intro n
  induction n with
  | zero => intro bits; exact Nat.zero_lt_one
  | succ n ih =>
    intro bits
    have bound := ih (fun i => bits i.succ)
    have low := toNat_le_one (bits 0)
    rw [number, pow_succ]
    omega

theorem number_injective (n : ℕ) : Function.Injective (number n) := by
  induction n with
  | zero => intro a b _; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro a b eq
    rw [number, number] at eq
    have la := toNat_le_one (a 0)
    have lb := toNat_le_one (b 0)
    have low : (a 0).toNat = (b 0).toNat := by omega
    have high : number n (fun i => a i.succ) = number n (fun i => b i.succ) := by omega
    funext i
    refine Fin.cases ?_ (fun j => congrFun (ih high) j) i
    have inject : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
    exact inject _ _ low

def bitsOf : (n : ℕ) → ℕ → Fin n → Bool
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cases (decide (x % 2 = 1)) (bitsOf n (x / 2))

theorem number_bitsOf (n x : ℕ) (bound : x < 2 ^ n) : number n (bitsOf n x) = x := by
  induction n generalizing x with
  | zero =>
    have zero : x = 0 := by simpa using bound
    simp [number, zero]
  | succ n ih =>
    have smaller : x / 2 < 2 ^ n := by rw [pow_succ] at bound; omega
    rw [number]
    simp only [bitsOf, Fin.cases_zero, Fin.cases_succ]
    rw [ih _ smaller]
    by_cases odd : x % 2 = 1 <;> simp [odd] <;> omega

end RSGPaper.EIGBinaryAddress

end

section

set_option autoImplicit false

namespace RSGPaper.ChartTransporters

open RSGRecognition

section Relation

variable {A : Type} [AddCommGroup A] [Module (ZMod 2) A]

def Between (P Q : A → Prop) (a : A) : Prop := ∀ x, P x ↔ Q (x + a)

def stabilizer (Q : A → Prop) : Submodule (ZMod 2) A where
  carrier := {a | Between Q Q a}
  zero_mem' x := by simp
  add_mem' := by
    intro a b ha hb
    change Between Q Q a at ha
    change Between Q Q b at hb
    intro x
    rw [← add_assoc]
    exact (ha x).trans (hb (x + a))
  smul_mem' := by
    intro c a ha
    have bit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases bit c with rfl | rfl
    · intro x
      rw [zero_smul, add_zero]
    · simpa only [one_smul] using ha

end Relation

variable {d r : ℕ}

def adjacentAt {V : Type} (G : SimpleGraph V) (ch : BinaryChart V) (p q : Pos ch.d) :
    Lab ch.r × Lab ch.r → Prop :=
  fun labels => G.Adj (ch.coord.symm (p, labels.1)) (ch.coord.symm (q, labels.2))

end RSGPaper.ChartTransporters

end

section

set_option autoImplicit false

namespace RSGPaper.ChartNumericInput

open RSGRecognition
open ChartParser
open EIGNumericRuntime
open ChartTransporters
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary
open QMCNumericRuntime (parser_take_poly parser_drop_poly)

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => read (chartInstanceWord G isAdj ch)

theorem vectorCode_lt {s : ℕ} (v : Fin s → ZMod 2) : vectorCode v < 2 ^ s :=
  EIGBinaryAddress.number_lt _ _

theorem vectorCode_injective (s : ℕ) : Function.Injective (@vectorCode s) := by
  intro v w h
  have value := EIGBinaryAddress.number_injective s h
  have inject : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b := by decide
  funext i
  exact inject _ _ (congrFun value i)

theorem vectorCode_exists {s v : ℕ} (small : v < 2 ^ s) : ∃ x : Fin s → ZMod 2, vectorCode x = v := by
  let x (j : Fin s) : ZMod 2 := if EIGBinaryAddress.bitsOf s v j then 1 else 0
  refine ⟨x, ?_⟩
  have bits : (fun j => decide (x j = 1)) = EIGBinaryAddress.bitsOf s v := by
    funext j
    cases h : EIGBinaryAddress.bitsOf s v j <;> simp [x, h]
  rw [vectorCode, bits, EIGBinaryAddress.number_bitsOf _ _ small]

end Correct

end RSGPaper.ChartNumericInput

end

section

set_option autoImplicit false

namespace RSGPaper.TransporterDual

open RSGRecognition
open ChartTransporters
open ChartNumericInput
open NumericTransporters
open OAI.MetricKMedian.Binary.Automatic
open EIGAmbientLabel (Bit Bits)

open QMCNumericRuntime (parser_take_poly)

def rowForm {s : ℕ} (a : Bits s) : Bits s →ₗ[Bit] Bit :=
  ∑ i : Fin s, a i • LinearMap.proj i

def form {s : ℕ} (a b : Bits s) : Bits s × Bits s →ₗ[Bit] Bit :=
  (rowForm a).comp (LinearMap.fst _ _ _) + (rowForm b).comp (LinearMap.snd _ _ _)

section Correct

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n))

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)

end Correct

end RSGPaper.TransporterDual

end

section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace RSGPaper.ChartEquationIndex

open RSGRecognition
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartPackedEquations
open NumericTransporters (Offset)

inductive Typed (n d r : ℕ) where
  | transport (a p q : Pos d) (c e : Lab r)
  | zero (p : Pos d) (j : Fin r)
  | closure (a b p : Pos d) (j : Fin r)
  | involution (u v : Fin n) (p : Pos d) (j : Fin r)
  | endpoint (u v : Fin n) (j : Fin r)

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask

end Valid

end RSGPaper.ChartEquationIndex

end

section

set_option autoImplicit false

namespace RSGPaper.ChartLayout

open EIGAmbientLabel (Bit Bits)

def atIndex (m i : ℕ) : Bits m →ₗ[Bit] Bit :=
  if h : i < m then LinearMap.proj ⟨i,h⟩ else 0

end RSGPaper.ChartLayout

end

section

set_option autoImplicit false

namespace RSGPaper.ChartLinearLifts

open RSGRecognition
open ChartTransporters
open ChartActions
open ChartLiftFamilies
open ChartTestSemantics
open ChartFactors

variable {V : Type} (G : SimpleGraph V) (ch : BinaryChart V)

abbrev Site := Pos ch.d
abbrev Label := Lab ch.r
abbrev Base := Site ch → Site ch → Site ch → Label ch × Label ch

def Target (a p q : Site ch) : Label ch × Label ch → Prop :=
  adjacentAt G ch (p + a) (q + a)

abbrev Variables (m : ℕ) :=
  (Site ch → Profiles ch) × Space m × (Site ch × Site ch → Space m) × (V × V → Space m)

def LinearConditions {m : ℕ} (K : Space m →ₗ[Bit] Profiles ch) (base : Base ch) (x : Variables ch m) : Prop :=
  let lift := x.1
  (∀ a p q, ∀ ℓ ∈ (stabilizer (Target G ch a p q)).dualAnnihilator,
    ℓ (lift a p, lift a q) = ℓ (base a p q)) ∧
  lift 0 = K x.2.1 ∧
  (∀ a b, lift b + shiftProfile ch b (lift a) + lift (a + b) = K (x.2.2.1 (a,b))) ∧
  (∀ u v, G.Adj u v →
    let a := ChartZeroLabels.direction ch u v
    let f := lift a + K (x.2.2.2 (u,v))
    delta a f = 0 ∧
      f (ch.coord u).1 = (ch.coord u).2 + (ch.coord v).2 ∧
      f (ch.coord v).1 = (ch.coord v).2 + (ch.coord u).2)

end RSGPaper.ChartLinearLifts

end

section

set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable section

namespace RSGPaper.ChartPackedSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartLayout
open ChartModelSemantics

open OAI.MetricKMedian.Binary

def vectorEquiv (w : ℕ) : Space w ≃ Fin (2 ^ w) :=
  Equiv.ofBijective (fun x => ⟨vectorCode x, vectorCode_lt x⟩) (by
    constructor
    · intro x y eq
      exact vectorCode_injective _ (congrArg Fin.val eq)
    · intro i
      obtain ⟨x, hx⟩ := vectorCode_exists i.isLt
      exact ⟨x, Fin.ext hx⟩)

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "modelBits" => model data mask
local notation "sites" => (2 ^ ch.d)
local notation "rankWidth" => nkernel modelBits
local notation "N" => ChartLayout.length sites ch.r rankWidth n

def liftLinear (a p : Pos ch.d) : Space N →ₗ[Bit] Lab ch.r :=
  LinearMap.pi fun j => atIndex N (liftStart modelBits (vectorCode a) (vectorCode p) + j.val)

def zeroLinear : Space N →ₗ[Bit] Space rankWidth :=
  LinearMap.pi fun j => atIndex N (zeroOffset modelBits + j.val)

def closureLinear (a b : Pos ch.d) : Space N →ₗ[Bit] Space rankWidth :=
  LinearMap.pi fun j => atIndex N (closureStart modelBits (vectorCode a) (vectorCode b) + j.val)

def edgeLinear (u v : Fin n) : Space N →ₗ[Bit] Space rankWidth :=
  LinearMap.pi fun j => atIndex N (edgeStart modelBits u.val v.val + j.val)

def extract (x : Space N) : Variables ch rankWidth :=
  (fun a p => liftLinear G isAdj ch mask a p x,
    zeroLinear G isAdj ch mask x,
    fun ab => closureLinear G isAdj ch mask ab.1 ab.2 x,
    fun uv => edgeLinear G isAdj ch mask uv.1 uv.2 x)

end Valid

end RSGPaper.ChartPackedSemantics

end

section

set_option autoImplicit false
set_option maxHeartbeats 650000

noncomputable section

namespace RSGPaper.ChartLiftSolverSemantics

open RSGRecognition
open ChartFactors
open ChartNumericInput
open ChartModelBits
open ChartPackedLifts
open ChartTransporters
open ChartLiftFamilies
open ChartLinearLifts
open ChartPackedSemantics
open ChartPackedEquations
open ChartEquationIndex

open OAI.MetricKMedian.Binary

section Valid

variable {n : ℕ} (G : SimpleGraph (Fin n)) (isAdj : DecidableRel G.Adj) (ch : BinaryChart (Fin n)) (mask : ℕ)

local notation "data" => ChartNumericInput.read (chartInstanceWord G isAdj ch)
local notation "q" => model data mask
local notation "rankWidth" => nkernel q
local notation "N" => ChartLayout.length (2 ^ ch.d) ch.r rankWidth n
local notation "K" => kernel G isAdj ch mask
local notation "X" => Space N

def slot (a p t : Pos ch.d) : NumericTransporters.Slot :=
  (data, vectorCode p, vectorCode t, vectorCode a)

def labelOf (x : ℕ) : Lab ch.r :=
  (vectorEquiv ch.r).symm ⟨x % (2 ^ ch.r), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def chosenBase (a p t : Pos ch.d) : Lab ch.r × Lab ch.r :=
  let raw := NumericTransporters.baseOffset (slot G isAdj ch a p t)
  (labelOf ch raw.1, labelOf ch raw.2)

abbrev RowTag := Typed n ch.d ch.r

def kernelAt (p : Pos ch.d) : Space rankWidth →ₗ[Bit] Lab ch.r :=
  (LinearMap.proj p).comp K

def liftAt (a p : Pos ch.d) : X →ₗ[Bit] Lab ch.r :=
  liftLinear G isAdj ch mask a p

def zeroAt (p : Pos ch.d) : X →ₗ[Bit] Lab ch.r :=
  liftAt G isAdj ch mask 0 p + (kernelAt G isAdj ch mask p).comp (zeroLinear G isAdj ch mask)

def closureAt (a b p : Pos ch.d) : X →ₗ[Bit] Lab ch.r :=
  liftAt G isAdj ch mask b p + liftAt G isAdj ch mask a (p+b) + liftAt G isAdj ch mask (a+b) p +
    (kernelAt G isAdj ch mask p).comp (closureLinear G isAdj ch mask a b)

def edgeAt (u v : Fin n) (p : Pos ch.d) : X →ₗ[Bit] Lab ch.r :=
  liftAt G isAdj ch mask (ChartZeroLabels.direction ch u v) p +
    (kernelAt G isAdj ch mask p).comp (edgeLinear G isAdj ch mask u v)

def constrained (a p t : Pos ch.d) (c e : Lab ch.r) : Bool :=
  TransporterDual.dual (slot G isAdj ch a p t) (vectorCode c,vectorCode e)

def rowValue : RowTag ch → X →ₗ[Bit] Bit
  | .transport a p t c e =>
    if constrained G isAdj ch a p t c e then
      (TransporterDual.form c e).comp ((liftAt G isAdj ch mask a p).prod (liftAt G isAdj ch mask a t))
    else 0
  | .zero p j => (LinearMap.proj j).comp (zeroAt G isAdj ch mask p)
  | .closure a b p j => (LinearMap.proj j).comp (closureAt G isAdj ch mask a b p)
  | .involution u v p j =>
    @ite _ (G.Adj u v) (isAdj u v)
      ((LinearMap.proj j).comp (edgeAt G isAdj ch mask u v p +
        edgeAt G isAdj ch mask u v (p + ChartZeroLabels.direction ch u v))) 0
  | .endpoint u v j =>
    @ite _ (G.Adj u v) (isAdj u v)
      ((LinearMap.proj j).comp (edgeAt G isAdj ch mask u v (ch.coord u).1)) 0

def rowRhs : RowTag ch → Bit
  | .transport a p t c e =>
    if constrained G isAdj ch a p t c e then TransporterDual.form c e (chosenBase G isAdj ch a p t) else 0
  | .endpoint u v j => @ite _ (G.Adj u v) (isAdj u v) (((ch.coord u).2 + (ch.coord v).2) j) 0
  | _ => 0

end Valid

end RSGPaper.ChartLiftSolverSemantics

end


