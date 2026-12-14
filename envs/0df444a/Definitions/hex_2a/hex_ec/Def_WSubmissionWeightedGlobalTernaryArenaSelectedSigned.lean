-- Prove2me | Definitions.hex_2a.hex_ec.Def_WSubmissionWeightedGlobalTernaryArenaSelectedSigned
-- name    : WSubmissionWeightedGlobalTernaryArenaSelectedSigned
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:28:59.557889+00:00
-- url     : https://prove2.me/theorems/2aecec26-57d8-599f-85e5-7b00dbaee2a4
-- title:
--   W module Submission.Weighted.Global.TernaryArenaSelectedSigned
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_4c.hex_cf.Def_WSubmissionWeightedGlobalTernaryArenaSelectedTerminal
import Definitions.hex_c1.hex_62.Def_WSubmissionWeightedGlobalTernarySignedFeatureHash
import Definitions.hex_40.hex_da.Def_WSubmissionWeightedGlobalTernaryArenaNativeComplete
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaSelectedSigned
open TernarySignedReduction TernarySignedLayout WeightedGlobalNativeRequesterCoverage
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSelectedBudgets
open WeightedGlobalArenaSelectedTerminal WeightedGlobalArenaBudgetExistence WeightedGlobalCoverGoodMaps
set_option maxHeartbeats 5000000
variable {p m F : ℕ} [Fact p.Prime]

def featureMap (J : ℕ) : (Coordinate J→ZMod p)→ₗ[ZMod p] (Fin (J+2)→ZMod p) where
  toFun v i := if h : i.val<J then v (.inl ⟨i.val,h⟩) else if i.val=J then v (.inr false) else v (.inr true)
  map_add' v w := by funext i; dsimp; split_ifs <;> rfl
  map_smul' c v := by funext i; dsimp; split_ifs <;> rfl

theorem featureMap_raw {J : ℕ} (raw : Coordinate J→ℤ) :
    featureMap J (field raw)=(fun i => (feature raw i.val : ZMod p)) := by
  funext i
  unfold featureMap field feature
  dsimp
  split_ifs <;> rfl

def selectedHash (A : Inputs) (s : State (p := p) A) (r : ℕ) :
    (Coordinate A.J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p) :=
  (hashMap A s r).comp (featureMap A.J)

theorem selectedHash_raw (A : Inputs) (s : State (p := p) A) (r : ℕ) (raw : Coordinate A.J→ℤ) :
    selectedHash A s r (field raw)=hashMap A s r (fun i => (feature raw i.val : ZMod p)) := by
  exact congrArg (hashMap A s r) (featureMap_raw raw)

def left (U radix J : ℕ) (B : ℕ→ℤ) (j i : ℕ) : ℤ := feature (leftRaw U radix J (B j)) i
def right (U radix J : ℕ) (C : ℕ→ℤ) (j i : ℕ) : ℤ := feature (rightRaw U radix J (C j)) i
def requester (U radix J : ℕ) (A : ℕ→ℤ) (t i : ℕ) : ℤ :=
  feature (requesterRaw U radix J (A (position J t)) (TernaryCarryCode.carryFromCode J (t%(2^J)))) i

def base (I : Input) (J nA : ℕ) : Input :=
  {I with positions:=position J, requesterCount:=nA*2^J}

/-- Both the requester/carry occurrence count and its provenance match the
literal actual native-completeness input, including all repeated targets. -/
theorem input_eq (I : Input) (A : Inputs) (s : State (p := p) A) (r U radix nA : ℕ)
    (X B C : ℕ→ℤ) :
    WeightedGlobalArenaSelectedTerminal.input (base I A.J nA) A s
      (left U radix A.J B) (right U radix A.J C) (requester U radix A.J X) r=
      WeightedGlobalArenaNativeComplete.input I U radix nA (selectedHash A s r) X B C := by
  have hL (j : ℕ) : sourceLeft (selectedHash A s r) U radix (B j)=
      hashMap A s r (fun t => (left U radix A.J B j t.val : ZMod p)) := selectedHash_raw A s r _
  have hR (j : ℕ) : sourceRight (selectedHash A s r) U radix (C j)=
      hashMap A s r (fun t => (right U radix A.J C j t.val : ZMod p)) := selectedHash_raw A s r _
  have hO (j : ℕ) : target (selectedHash A s r) U radix X j=
      (TernaryExtensionEncoding.coefficientCode
        (hashMap A s r (fun t => (requester U radix A.J X j t.val : ZMod p))) : ℤ) := by
    unfold target
    rw [selectedHash_raw]
    rfl
  unfold WeightedGlobalArenaSelectedTerminal.input WeightedGlobalArenaPrefixGroups.input base WeightedGlobalArenaNativeComplete.input
  congr 1
  · funext j
    rw [hL]
    rfl
  · funext j
    rw [hR]
    rfl
  · funext j
    rw [hO]
    rfl

/-- Direct final-solver interface: exact literal signed native potential is
zero for the selected original row state. -/
theorem native_signed_zero (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (A : Inputs)
    (K n U0 r U radix nA M C0 : ℕ) (s : State (p := p) A) (X B C : ℕ→ℤ)
    (hbudget : Budget maps τ cap Q (base I A.J nA) A K n U0
      (left U radix A.J B) (right U radix A.J C) (requester U radix A.J X) r s)
    (hb : 0<9*pairFactor m F K)
    (hdrift : (9*pairFactor m F K)^4*M^(4*K+3)≤(p^(2*K))^4)
    (hcover : n^2≤M^r) (hinit : U0^4≤C0*n^(8*K+5)) (hn : C0<n) :
    WeightedGlobalNativeTensorScore.pairedPotential
      (setup (r := r) maps τ cap Q
        (WeightedGlobalArenaNativeComplete.input I U radix nA (selectedHash A s r) X B C)) K A.J
      (fun j i => feature (leftRaw U radix A.J (B j)) i)
      (fun j i => feature (rightRaw U radix A.J (C j)) i)=0 := by
  have hz := native_zero maps τ cap Q (base I A.J nA) A K n U0
    (left U radix A.J B) (right U radix A.J C) (requester U radix A.J X) r s M C0
    hbudget hb hdrift hcover hinit hn
  rw [input_eq] at hz
  exact hz

theorem left_bound {U radix J : ℕ} (hb : 1<radix) (B : ℕ→ℤ) (j i : ℕ) :
    (left U radix J B j i).natAbs≤radix := by
  have hh := feature_abs (TernarySignedModes.leftRaw_abs (U := U) (J := J) hb (B j)) i
  rw [←Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem right_bound {U radix J : ℕ} (hb : 1<radix) (C : ℕ→ℤ) (j i : ℕ) :
    (right U radix J C j i).natAbs≤radix := by
  have hh := feature_abs (TernarySignedModes.rightRaw_abs (U := U) (J := J) hb (C j)) i
  rw [←Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem requester_bound {U radix J : ℕ} (hb : 1<radix) (X : ℕ→ℤ) (j i : ℕ) :
    (requester U radix J X j i).natAbs≤radix := by
  have hh := feature_abs (TernarySignedModes.requesterRaw_abs (U := U) (J := J) hb
    (X (position J j)) (TernaryCarryCode.carryFromCode J (j%(2^J)))) i
  rw [←Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem signed_nonnegative {x : ℤ} {b : ℕ} (hb : b≤p) (hx : x.natAbs≤b) : 0≤(p : ℤ)+x := by
  have hab : |x|≤(b : ℤ) := by rw [←Int.natCast_natAbs]; exact_mod_cast hx
  have hp : (b : ℤ)≤p := by exact_mod_cast hb
  have hh := (abs_le.mp hab).1
  omega

/-- No multiplicity is lost when packed keys replace original row vectors. -/
theorem key_collisions (A : Inputs) (s : State (p := p) A) (r q : ℕ) (L : ℕ→ℕ→ℤ) :
    (TernaryOriginalCollisions.collisionPairs (fun i : Fin q =>
      TernaryExtensionEncoding.coefficientCode (hashMap A s r (fun t => (L i.val t.val : ZMod p))))).card=
      collisions A s.row L r q := by
  congr 1
  ext ab
  simp only [TernaryOriginalCollisions.collisionPairs,Finset.mem_filter,Finset.mem_univ,true_and,
    (TernaryExtensionEncoding.coefficientCode_injective r).eq_iff]
  rfl

theorem left_key_collisions (A : Inputs) (s : State (p := p) A) (r q U radix : ℕ) (B : ℕ→ℤ) :
    (TernaryOriginalCollisions.collisionPairs (fun i : Fin q =>
      TernaryExtensionEncoding.coefficientCode (sourceLeft (selectedHash A s r) U radix (B i.val)))).card=
      collisions A s.row (left U radix A.J B) r q := by
  simp_rw [sourceLeft,selectedHash_raw]
  exact key_collisions A s r q (left U radix A.J B)

theorem right_key_collisions (A : Inputs) (s : State (p := p) A) (r q U radix : ℕ) (C : ℕ→ℤ) :
    (TernaryOriginalCollisions.collisionPairs (fun i : Fin q =>
      TernaryExtensionEncoding.coefficientCode (sourceRight (selectedHash A s r) U radix (C i.val)))).card=
      collisions A s.row (right U radix A.J C) r q := by
  simp_rw [sourceRight,selectedHash_raw]
  exact key_collisions A s r q (right U radix A.J C)

end ThreeSum.WeightedGlobalArenaSelectedSigned
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


