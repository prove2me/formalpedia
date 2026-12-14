-- Prove2me | Definitions.hex_c1.hex_62.Def_WSubmissionWeightedGlobalTernarySignedFeatureHash
-- name    : WSubmissionWeightedGlobalTernarySignedFeatureHash
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T13:25:00.65346+00:00
-- url     : https://prove2.me/theorems/c16201a9-aa57-5a9b-bb60-56acac5a7cb8
-- title:
--   W module Submission.Weighted.Global.TernarySignedFeatureHash
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_f7.hex_74.Def_WSubmissionThreeSumTernaryOriginalKeyCodes
import Definitions.hex_c7.hex_cf.Def_WSubmissionWeightedGlobalTernaryNativeRequesterCoverage
import Definitions.hex_66.hex_3f.Def_WSubmissionThreeSumTernarySignedModes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalSignedFeatureHash
open TernarySignedReduction TernarySignedLayout WeightedGlobalNativeRequesterCoverage
variable {p J r : ℕ} [Fact p.Prime]

def unfeature (J : ℕ) : (Fin (J+2)→ZMod p)→ₗ[ZMod p] (Coordinate J→ZMod p) where
  toFun v := Sum.elim (fun j => v ⟨j.val,by omega⟩)
    (fun t => if t then v ⟨J+1,by omega⟩ else v ⟨J,by omega⟩)
  map_add' v w := by funext k; cases k with
    | inl j => rfl
    | inr t => cases t <;> rfl
  map_smul' c v := by funext k; cases k with
    | inl j => rfl
    | inr t => cases t <;> rfl

theorem unfeature_cast (raw : Coordinate J→ℤ) :
    unfeature J (fun i => (feature raw i.val : ZMod p))=field raw := by
  funext k
  cases k with
  | inl j => simp [unfeature,feature,field,j.isLt]
  | inr t => cases t <;> simp [unfeature,feature,field]

def hash (H : (Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p)) :
    (Fin (J+2)→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p) := H.comp (unfeature J)

theorem hash_raw (H : (Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p))
    (raw : Coordinate J→ℤ) :
    hash H (fun i => (feature raw i.val : ZMod p))=H (field raw) := by
  exact congrArg H (unfeature_cast raw)

theorem left_hash (H : (Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p)) (U radix : ℕ) (b : ℤ) :
    hash H (fun i => (feature (leftRaw U radix J b) i.val : ZMod p))=sourceLeft H U radix b :=
  hash_raw H _
theorem right_hash (H : (Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p)) (U radix : ℕ) (c : ℤ) :
    hash H (fun i => (feature (rightRaw U radix J c) i.val : ZMod p))=sourceRight H U radix c :=
  hash_raw H _

theorem left_tags (U radix J : ℕ) (b : ℤ) :
    feature (leftRaw U radix J b) J=1 ∧ feature (leftRaw U radix J b) (J+1)=0 := by
  simp [feature,leftRaw]
theorem right_tags (U radix J : ℕ) (c : ℤ) :
    feature (rightRaw U radix J c) J=0 ∧ feature (rightRaw U radix J c) (J+1)=1 := by
  simp [feature,rightRaw]

theorem physical_sound {U radix : ℕ} {b c b' c' : ℤ}
    (hb : 1<radix) (hp : 2*radix<p)
    (hB : |b|≤(U : ℤ)) (hC : |c|≤(U : ℤ)) (hB' : |b'|≤(U : ℤ)) (hC' : |c'|≤(U : ℤ))
    (hcap : 4*U<radix^J)
    (he : (fun i : Fin (J+2) => (feature (leftRaw U radix J b) i.val : ZMod p))+
      (fun i => (feature (rightRaw U radix J c) i.val : ZMod p))=
      (fun i : Fin (J+2) => (feature (leftRaw U radix J b') i.val : ZMod p))+
      (fun i => (feature (rightRaw U radix J c') i.val : ZMod p))) : c-b=c'-b' := by
  apply TernarySignedModes.fieldMode_physical_sound hb hp hB hC hB' hC' hcap
  have hh := congrArg (unfeature (p := p) J) he
  rw [map_add,map_add,unfeature_cast,unfeature_cast,unfeature_cast,unfeature_cast] at hh
  intro k
  simpa only [field,TernarySignedModes.fieldMode,TernarySignedModes.rawMode,
    Int.cast_add,Pi.add_apply] using congrFun hh k

/-- Distinct original integers remain distinct full signed feature vectors
before the row menu is applied. -/
theorem left_injective {U radix n : ℕ} (B : Fin n→ℤ)
    (hb : 1<radix) (hp : 2*radix<p) (hcap : 4*U<radix^J)
    (hB : ∀ i, |B i|≤(U : ℤ)) (hinj : Function.Injective B) :
    Function.Injective (fun i : Fin n => fun t : Fin (J+2) =>
      (feature (leftRaw U radix J (B i)) t.val : ZMod p)) := by
  intro i j he
  apply hinj
  have hh := physical_sound hb hp (hB i) (show |(0 : ℤ)|≤(U : ℤ) by simp)
    (hB j) (show |(0 : ℤ)|≤(U : ℤ) by simp) hcap
    (congrArg (fun v : Fin (J+2)→ZMod p => v+
      (fun t => (feature (rightRaw U radix J 0) t.val : ZMod p))) he)
  simpa only [zero_sub,neg_inj] using hh

theorem right_injective {U radix n : ℕ} (C : Fin n→ℤ)
    (hb : 1<radix) (hp : 2*radix<p) (hcap : 4*U<radix^J)
    (hC : ∀ i, |C i|≤(U : ℤ)) (hinj : Function.Injective C) :
    Function.Injective (fun i : Fin n => fun t : Fin (J+2) =>
      (feature (rightRaw U radix J (C i)) t.val : ZMod p)) := by
  intro i j he
  apply hinj
  have hh := physical_sound hb hp (show |(0 : ℤ)|≤(U : ℤ) by simp) (hC i)
    (show |(0 : ℤ)|≤(U : ℤ) by simp) (hC j) hcap
    (congrArg (fun v : Fin (J+2)→ZMod p =>
      (fun t => (feature (leftRaw U radix J 0) t.val : ZMod p))+v) he)
  simpa only [sub_zero] using hh

end ThreeSum.WeightedGlobalSignedFeatureHash
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


