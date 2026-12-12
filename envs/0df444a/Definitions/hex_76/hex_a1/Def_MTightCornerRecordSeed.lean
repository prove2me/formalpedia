-- Prove2me | Definitions.hex_76.hex_a1.Def_MTightCornerRecordSeed
-- name    : MTightCornerRecordSeed
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:17:40.860144+00:00
-- url     : https://prove2.me/theorems/76a1b490-c557-5697-8c5c-0cbadd25efda
-- title:
--   Matroid prophet module Submission.TightCorner.RecordSeed
-- statement:
--   Module `Submission.TightCorner.RecordSeed` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/RecordSeed.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_ee.hex_22.Def_MOAIProbabilityMatroidProphetCandidates
import Definitions.hex_2a.hex_45.Def_MOAIProbabilityMatroidProphetSeedLaw

/-! An exact layout of the record's 53 unbiased bits per element and 27 shared
unbiased bits. Each threshold coordinate is represented by its constituent bits. -/

namespace TightCorner

open OAI.MatroidProphet MeasureTheory

abbrev RecordLocalSeed := Bool × ((Fin 8 → Bool) × ((Fin 8 → Bool) ×
  ((Fin 18 → Bool) × (Fin 18 → Bool))))
abbrev RecordLocalDComplement := Bool × ((Fin 8 → Bool) × ((Fin 18 → Bool) × (Fin 18 → Bool)))
abbrev RecordLocalCTComplement := Bool × ((Fin 8 → Bool) × ((Fin 8 → Bool) × (Fin 18 → Bool)))
abbrev RecordLocalDCTail := Bool × ((Fin 8 → Bool) × (Fin 18 → Bool))
abbrev RecordSharedSeed := (Fin 25 → Bool) × ((Fin 1 → Bool) × Bool)
abbrev RecordSeed (n : ℕ) := (Fin n → RecordLocalSeed) × RecordSharedSeed

def recordLocalDTranspose : RecordLocalSeed ≃ (Fin 8 → Bool) × RecordLocalDComplement where
  toFun r := (r.2.2.1, (r.1, (r.2.1, r.2.2.2)))
  invFun x := (x.2.1, (x.2.2.1, (x.1, x.2.2.2)))
  left_inv := by intro r; cases r; rfl
  right_inv := by intro x; cases x; rfl

def recordLocalCTranspose : RecordLocalSeed ≃ (Fin 18 → Bool) × RecordLocalCTComplement where
  toFun r := (r.2.2.2.1, (r.1, (r.2.1, (r.2.2.1, r.2.2.2.2))))
  invFun x := (x.2.1, (x.2.2.1, (x.2.2.2.1, (x.1, x.2.2.2.2))) )
  left_inv := by intro r; cases r; rfl
  right_inv := by intro x; cases x; rfl

def recordLocalTTranspose : RecordLocalSeed ≃ (Fin 18 → Bool) × RecordLocalCTComplement where
  toFun r := (r.2.2.2.2, (r.1, (r.2.1, (r.2.2.1, r.2.2.2.1))))
  invFun x := (x.2.1, (x.2.2.1, (x.2.2.2.1, (x.2.2.2.2, x.1))) )
  left_inv := by intro r; cases r; rfl
  right_inv := by intro x; cases x; rfl

def recordLocalDCTranspose : RecordLocalSeed ≃
    (Fin 8 → Bool) × ((Fin 18 → Bool) × RecordLocalDCTail) where
  toFun r := (r.2.2.1, (r.2.2.2.1, (r.1, (r.2.1, r.2.2.2.2))))
  invFun x := (x.2.2.1, (x.2.2.2.1, (x.1, (x.2.1, x.2.2.2.2))))
  left_inv := by intro r; cases r; rfl
  right_inv := by intro x; cases x; rfl

def recordLocalCTTranspose : RecordLocalSeed ≃
    (Fin 18 → Bool) × ((Fin 18 → Bool) × (Bool × ((Fin 8 → Bool) × (Fin 8 → Bool)))) where
  toFun r := (r.2.2.2.1, (r.2.2.2.2, (r.1, (r.2.1, r.2.2.1))))
  invFun x := (x.2.2.1, (x.2.2.2.1, (x.2.2.2.2, (x.1, x.2.1))))
  left_inv := by intro r; cases r; rfl
  right_inv := by intro x; cases x; rfl

/-- Splits the first element's local bits from the remaining per-element and shared seed bits. -/
noncomputable def recordSeedFirstLocalEquiv (n : ℕ) :
    RecordSeed (n + 1) ≃ RecordLocalSeed × RecordSeed n :=
  (Equiv.prodCongr (Fin.consEquiv (fun _ : Fin (n + 1) => RecordLocalSeed)).symm
    (Equiv.refl RecordSharedSeed)).trans
      (Equiv.prodAssoc RecordLocalSeed (Fin n → RecordLocalSeed) RecordSharedSeed)

noncomputable def recordLocalPiSubtypeEquiv {α : Type*}
    (n : ℕ) (p : α → Prop) [DecidablePred p] :
    {f : Fin n → α // ∀ i, p (f i)} ≃ (Fin n → {x : α // p x}) where
  toFun f i := ⟨f.1 i, f.2 i⟩
  invFun f := ⟨fun i => (f i).1, fun i => (f i).2⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    rfl
  right_inv f := by
    funext i
    apply Subtype.ext
    rfl

noncomputable def recordLocalPiDependentSubtypeEquiv {α ι : Type*} [Fintype ι]
    (p : ι → α → Prop) [∀ i, DecidablePred (p i)] :
    {f : (i : ι) → α // ∀ i, p i (f i)} ≃
      ((i : ι) → {x : α // p i x}) where
  toFun f i := ⟨f.1 i, f.2 i⟩
  invFun f := ⟨fun i => (f i).1, fun i => (f i).2⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    rfl
  right_inv f := by
    funext i
    apply Subtype.ext
    rfl

noncomputable def recordSeedReindexEquiv (n : ℕ) (σ : Fin n ≃ Fin n) :
    RecordSeed n ≃ RecordSeed n where
  toFun x := (fun i => x.1 (σ i), x.2)
  invFun x := (fun i => x.1 (σ.symm i), x.2)
  left_inv x := by
    cases x with
    | mk v sh =>
      apply Prod.ext
      · funext i
        simp
      · rfl
  right_inv x := by
    cases x with
    | mk v sh =>
      apply Prod.ext
      · funext i
        simp
      · rfl

def recordMaxBit {n : ℕ} (r : RecordSeed n) (e : Fin n) : Bool := (r.1 e).1

def recordHBits {n : ℕ} (r : RecordSeed n) (e : Fin n) : Fin 8 → Bool :=
  (r.1 e).2.1

def recordDBits {n : ℕ} (r : RecordSeed n) (e : Fin n) : Fin 8 → Bool :=
  (r.1 e).2.2.1

def recordCBits {n : ℕ} (r : RecordSeed n) (e : Fin n) : Fin 18 → Bool :=
  (r.1 e).2.2.2.1

def recordTBits {n : ℕ} (r : RecordSeed n) (e : Fin n) : Fin 18 → Bool :=
  (r.1 e).2.2.2.2

def recordPhaseBits {n : ℕ} (r : RecordSeed n) : Fin 25 → Bool := r.2.1

def recordBranchBits {n : ℕ} (r : RecordSeed n) : Fin 1 → Bool := r.2.2.1

def recordParityBit {n : ℕ} (r : RecordSeed n) : Bool := r.2.2.2

noncomputable def recordBitCodeEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_bool, Fintype.card_fin])

noncomputable def recordBitCode {k : ℕ} (b : Fin k → Bool) : ℕ :=
  (recordBitCodeEquiv k b).val

def recordSetSeedEquiv (k : ℕ) : Finset (Fin k) ≃ (Fin k → Bool) where
  toFun S i := decide (i ∈ S)
  invFun b := Finset.univ.filter (fun i => b i = true)
  left_inv S := by
    ext i
    simp
  right_inv b := by
    funext i
    simp

def recordBitsOfSet {k : ℕ} (S : Finset (Fin k)) : Fin k → Bool :=
  recordSetSeedEquiv k S

/-- Exactly `m` of the `2^k` equally likely bit blocks pass the integer threshold. -/
theorem recordBitCode_lt_card (k m : ℕ) (hm : m ≤ 2 ^ k) :
    (Finset.univ.filter (fun b : Fin k → Bool => recordBitCode b < m)).card = m := by
  classical
  let E := recordBitCodeEquiv k
  have htransport :
      (Finset.univ.filter (fun b : Fin k → Bool => recordBitCode b < m)).card =
        (Finset.univ.filter (fun i : Fin (2 ^ k) => i.val < m)).card := by
    apply Finset.card_bij (fun b _ => E b)
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro a ha b hb h
      exact E.injective h
    · intro i hi
      refine ⟨E.symm i, ?_, E.apply_symm_apply i⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [E, recordBitCode] using
        (Finset.mem_filter.mp hi).2⟩
  rw [htransport]
  have hfin :
      (Finset.univ.filter (fun i : Fin (2 ^ k) => i.val < m)).card =
        min (2 ^ k) m := by
    simpa [Fin.lt_def] using (Fin.card_filter_val_lt (n := 2 ^ k) (m := m))
  rw [hfin, Nat.min_eq_right hm]

/-- Exactly the upper tail of the integer code occupies the remaining bit patterns. -/
theorem recordBitCode_ge_card (k m : ℕ) (hm : m ≤ 2 ^ k) :
    (Finset.univ.filter (fun b : Fin k → Bool => m ≤ recordBitCode b)).card =
      2 ^ k - m := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun b : Fin k → Bool => recordBitCode b < m)
  have hlt : (Finset.univ.filter (fun b : Fin k → Bool =>
      recordBitCode b < m)).card = m := recordBitCode_lt_card k m hm
  have htotal : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
    simp [Fintype.card_fun]
  have htail : Finset.univ.filter (fun b : Fin k → Bool =>
      ¬ recordBitCode b < m) = Finset.univ.filter (fun b => m ≤ recordBitCode b) := by
    ext b
    simp [Nat.not_lt]
  rw [htail, hlt, htotal] at hpart
  omega

/-- Under the fair product-bit law, an arbitrary finite event has probability equal to its
fraction of bit patterns. -/
theorem fair_bitBlock_event_probability (k : ℕ) (event : (Fin k → Bool) → Prop)
    [DecidablePred event] :
    bitsExpectation (fun _ : Fin k => (1 / 2 : ℝ)) Finset.univ
      (fun S => if event (recordBitsOfSet S) then 1 else 0) =
        ((Finset.univ.filter event).card : ℝ) / (2 ^ k) := by
  classical
  let P : Finset (Finset (Fin k)) := Finset.univ.powerset
  let E := recordSetSeedEquiv k
  have hcount : (P.filter (fun S => event (recordBitsOfSet S))).card =
      (Finset.univ.filter event).card := by
    apply Finset.card_bij (fun S _ => E S)
    · intro S hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩
    · intro S hS T hT hST
      exact E.injective hST
    · intro b hb
      refine ⟨E.symm b, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, E.apply_symm_apply b⟩
      simpa [E, recordSetSeedEquiv, recordBitsOfSet] using (Finset.mem_filter.mp hb).2
  have hw (S : Finset (Fin k)) (hS : S ∈ P) :
      bitsWeight (fun _ : Fin k => (1 / 2 : ℝ)) Finset.univ S = (1 / 2 : ℝ) ^ k := by
    unfold bitsWeight
    calc
      _ = ∏ _x ∈ Finset.univ, (1 / 2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro x hx
        split_ifs <;> norm_num
      _ = (1 / 2 : ℝ) ^ k := by simp
  unfold bitsExpectation
  calc
    _ = ∑ S ∈ P, (1 / 2 : ℝ) ^ k * (if event (recordBitsOfSet S) then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [hw S hS]
    _ = (1 / 2 : ℝ) ^ k * (Finset.univ.filter event).card := by
      rw [← Finset.mul_sum, ← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcount]
    _ = ((Finset.univ.filter event).card : ℝ) / (2 ^ k) := by
      rw [div_pow]
      simp
      ring

/-- A fair `k`-bit block passes the canonical integer threshold with exact probability
`m / 2^k`; this is the product-Bernoulli law used for the D/C/T/branch masks. -/
theorem fair_recordBitCode_threshold (k m : ℕ) (hm : m ≤ 2 ^ k) :
    bitsExpectation (fun _ : Fin k => (1 / 2 : ℝ)) Finset.univ
      (fun S => if recordBitCode (recordBitsOfSet S) < m then 1 else 0) =
        (m : ℝ) / (2 ^ k) := by
  classical
  let P : Finset (Finset (Fin k)) := Finset.univ.powerset
  let E : Finset (Fin k) ≃ Fin (2 ^ k) :=
    (recordSetSeedEquiv k).trans (recordBitCodeEquiv k)
  have hcount : (P.filter (fun S => recordBitCode (recordBitsOfSet S) < m)).card = m := by
    calc
      _ = (Finset.univ.filter (fun i : Fin (2 ^ k) => i.val < m)).card := by
        apply Finset.card_bij (fun S _ => E S)
        · intro S hS
          simpa [E, recordBitCode, recordSetSeedEquiv, recordBitsOfSet] using (Finset.mem_filter.mp hS).2
        · intro S hS T hT hST
          exact E.injective hST
        · intro i hi
          refine ⟨E.symm i, ?_, E.apply_symm_apply i⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          simpa [E, recordBitCode, recordSetSeedEquiv, recordBitsOfSet] using (Finset.mem_filter.mp hi).2
      _ = m := by
        have hfin :
            (Finset.univ.filter (fun i : Fin (2 ^ k) => i.val < m)).card =
              min (2 ^ k) m := by
          simpa [Fin.lt_def] using (Fin.card_filter_val_lt (n := 2 ^ k) (m := m))
        rw [hfin, Nat.min_eq_right hm]
  have hw (S : Finset (Fin k)) (hS : S ∈ P) :
      bitsWeight (fun _ : Fin k => (1 / 2 : ℝ)) Finset.univ S = (1 / 2 : ℝ) ^ k := by
    unfold bitsWeight
    calc
      _ = ∏ _x ∈ Finset.univ, (1 / 2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro x hx
        split_ifs <;> norm_num
      _ = (1 / 2 : ℝ) ^ k := by simp
  unfold bitsExpectation
  calc
    _ = ∑ S ∈ P, (1 / 2 : ℝ) ^ k *
        (if recordBitCode (recordBitsOfSet S) < m then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [hw S hS]
    _ = (1 / 2 : ℝ) ^ k * m := by
      rw [← Finset.mul_sum]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcount]
    _ = (m : ℝ) / (2 ^ k) := by
      rw [div_pow]
      simp
      ring

noncomputable def recordHMask {n : ℕ} (r : RecordSeed n) : Finset (Fin n) :=
  Finset.univ.filter (fun e => recordBitCode (recordHBits r e) < 33)

noncomputable def recordDMask {n : ℕ} (r : RecordSeed n) : Finset (Fin n) :=
  Finset.univ.filter (fun e => recordBitCode (recordDBits r e) < 131)

noncomputable def liveC {n : ℕ} (r : RecordSeed n) : Finset (Fin n) :=
  Finset.univ.filter (fun e => recordBitCode (recordCBits r e) < 1080)

noncomputable def liveT {n : ℕ} (r : RecordSeed n) : Finset (Fin n) :=
  Finset.univ.filter (fun e => recordBitCode (recordTBits r e) < 1080)

noncomputable def recordCMask {n : ℕ} (r : RecordSeed n) : Finset (Fin n) :=
  Finset.univ.filter (fun e => recordBitCode (recordCBits r e) < 31840)

noncomputable def recordTMask {n : ℕ} (r : RecordSeed n) : Finset (Fin n) :=
  Finset.univ.filter (fun e => recordBitCode (recordTBits r e) < 31840)

noncomputable def recordPhaseCode {n : ℕ} (r : RecordSeed n) : ℕ := recordBitCode r.2.1

noncomputable def recordBranch {n : ℕ} (r : RecordSeed n) : Bool :=
  recordBitCode r.2.2.1 < 31840

theorem record_h_block_count :
    (Finset.univ.filter (fun b : Fin 8 → Bool => recordBitCode b < 33)).card = 33 := by
  exact recordBitCode_lt_card 8 33 (by norm_num)

theorem fair_h_block_probability :
    bitsExpectation (fun _ : Fin 8 => (1 / 2 : ℝ)) Finset.univ
      (fun S => if recordBitCode (recordBitsOfSet S) < 33 then 1 else 0) =
        (33 : ℝ) / 256 := by
  rw [fair_bitBlock_event_probability 8
    (fun b : Fin 8 → Bool => recordBitCode b < 33)]
  rw [record_h_block_count]
  norm_num

theorem uniform_product_fst_card {α β : Type*} [Fintype α] [Fintype β]
    (p : α → Prop) [DecidablePred p] [Fintype {a // p a}]
    [Fintype {x : α × β // p x.1}] :
    Fintype.card {x : α × β // p x.1} =
      Fintype.card {a // p a} * Fintype.card β := by
  rw [Fintype.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Fintype.card_prod]

/-- In a product decomposition, a threshold on one uniform Boolean block has its exact bit
frequency, regardless of the independent complement block. -/
theorem product_bitCode_threshold_probability {k : ℕ} {α γ : Type*} [Fintype α] [Fintype γ]
    [Nonempty γ] (E : α ≃ (Fin k → Bool) × γ) (m : ℕ) (hm : m ≤ 2 ^ k) :
    (Fintype.card {x : α // recordBitCode (E x).1 < m} : ℝ) /
      (Fintype.card α : ℝ) = (m : ℝ) / (2 ^ k) := by
  classical
  let p : (Fin k → Bool) → Prop := fun b => recordBitCode b < m
  have hnum : Fintype.card {x : α // p (E x).1} =
      Fintype.card {b : Fin k → Bool // p b} * Fintype.card γ := by
    calc
      _ = Fintype.card {x : (Fin k → Bool) × γ // p x.1} :=
        Fintype.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
      _ = _ := uniform_product_fst_card p
  have hden : Fintype.card α =
      Fintype.card (Fin k → Bool) * Fintype.card γ := by
    rw [Fintype.card_congr E, Fintype.card_prod]
  have hcount : Fintype.card {b : Fin k → Bool // p b} = m := by
    rw [Fintype.card_subtype]
    exact recordBitCode_lt_card k m hm
  have hbits : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp [Fintype.card_fun]
  rw [hnum, hden, hcount, hbits]
  push_cast
  have hγ : (Fintype.card γ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty γ›).ne'
  field_simp [hγ]

/-- A threshold depending only on one block of a uniform local tuple has the block's exact
fraction as its local probability, even with arbitrary independent unused bits alongside it. -/
theorem recordLocal_transposed_threshold_probability {k : ℕ} {γ : Type*} [Fintype γ]
    (E : RecordLocalSeed ≃ (Fin k → Bool) × γ) (m : ℕ) (hm : m ≤ 2 ^ k) :
    (Fintype.card {r : RecordLocalSeed // recordBitCode (E r).1 < m} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = (m : ℝ) / (2 ^ k) := by
  classical
  let p : (Fin k → Bool) → Prop := fun b => recordBitCode b < m
  have hnum : Fintype.card {r : RecordLocalSeed // p (E r).1} =
      Fintype.card {b : Fin k → Bool // p b} * Fintype.card γ := by
    calc
      _ = Fintype.card {x : (Fin k → Bool) × γ // p x.1} :=
        Fintype.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
      _ = _ := uniform_product_fst_card p
  have hden : Fintype.card RecordLocalSeed =
      Fintype.card (Fin k → Bool) * Fintype.card γ := by
    rw [Fintype.card_congr E, Fintype.card_prod]
  have hcount : Fintype.card {b : Fin k → Bool // p b} = m := by
    rw [Fintype.card_subtype]
    exact recordBitCode_lt_card k m hm
  have hbits : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp [Fintype.card_fun]
  rw [hnum, hden, hcount, hbits]
  push_cast
  have hγ : Nonempty γ := by
    obtain ⟨r⟩ := (inferInstance : Nonempty RecordLocalSeed)
    exact ⟨(E r).2⟩
  have hG : (Fintype.card γ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hγ).ne'
  field_simp [hG]

/-- Two independent threshold blocks retain their exact product probability in the complete
local seed tuple. -/
theorem recordLocal_two_transposed_threshold_probability {k l : ℕ} {γ : Type*}
    [Fintype γ]
    (E : RecordLocalSeed ≃ (Fin k → Bool) × ((Fin l → Bool) × γ))
    (m j : ℕ) (hm' : m ≤ 2 ^ k) (hj' : j ≤ 2 ^ l) :
    (Fintype.card {r : RecordLocalSeed //
      recordBitCode (E r).1 < m ∧ recordBitCode (E r).2.1 < j} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        ((m : ℝ) / (2 ^ k)) * ((j : ℝ) / (2 ^ l)) := by
  classical
  let p : (Fin k → Bool) → Prop := fun b => recordBitCode b < m
  let q : (Fin l → Bool) → Prop := fun b => recordBitCode b < j
  have hnum : Fintype.card {r : RecordLocalSeed //
      p (E r).1 ∧ q (E r).2.1} =
      Fintype.card {b : Fin k → Bool // p b} *
        Fintype.card {x : (Fin l → Bool) × γ // q x.1} := by
    calc
      _ = Fintype.card {x : (Fin k → Bool) × ((Fin l → Bool) × γ) //
          p x.1 ∧ q x.2.1} :=
        Fintype.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
      _ = _ := by
        rw [Fintype.card_congr (Equiv.subtypeProdEquivProd
          (p := p) (q := fun y : (Fin l → Bool) × γ => q y.1)), Fintype.card_prod]
  have hnum' : Fintype.card {x : (Fin l → Bool) × γ // q x.1} =
      Fintype.card {b : Fin l → Bool // q b} * Fintype.card γ :=
    uniform_product_fst_card q
  have hden : Fintype.card RecordLocalSeed =
      Fintype.card (Fin k → Bool) * (Fintype.card (Fin l → Bool) * Fintype.card γ) := by
    rw [Fintype.card_congr E, Fintype.card_prod, Fintype.card_prod]
  have hcountP : Fintype.card {b : Fin k → Bool // p b} = m := by
    rw [Fintype.card_subtype]
    exact recordBitCode_lt_card k m hm'
  have hcountQ : Fintype.card {b : Fin l → Bool // q b} = j := by
    rw [Fintype.card_subtype]
    exact recordBitCode_lt_card l j hj'
  have hbitsP : Fintype.card (Fin k → Bool) = 2 ^ k := by simp [Fintype.card_fun]
  have hbitsQ : Fintype.card (Fin l → Bool) = 2 ^ l := by simp [Fintype.card_fun]
  rw [hnum, hnum', hden, hcountP, hcountQ, hbitsP, hbitsQ]
  push_cast
  have hγ : Nonempty γ := by
    obtain ⟨r⟩ := (inferInstance : Nonempty RecordLocalSeed)
    exact ⟨(E r).2.2⟩
  have hγcard : (Fintype.card γ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hγ).ne'
  field_simp [hγcard]
  <;> ring

/-- Product probability for arbitrary predicates on two independently represented blocks. -/
theorem recordLocal_two_transposed_event_probability {k l : ℕ} {γ : Type*}
    [Fintype γ]
    (E : RecordLocalSeed ≃ (Fin k → Bool) × ((Fin l → Bool) × γ))
    (P : (Fin k → Bool) → Prop) (Q : (Fin l → Bool) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (m j : ℕ)
    (hP : Fintype.card {b : Fin k → Bool // P b} = m)
    (hQ : Fintype.card {b : Fin l → Bool // Q b} = j) :
    (Fintype.card {r : RecordLocalSeed // P (E r).1 ∧ Q (E r).2.1} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        ((m : ℝ) / (2 ^ k)) * ((j : ℝ) / (2 ^ l)) := by
  classical
  have hnum : Fintype.card {r : RecordLocalSeed // P (E r).1 ∧ Q (E r).2.1} =
      Fintype.card {b : Fin k → Bool // P b} *
        Fintype.card {x : (Fin l → Bool) × γ // Q x.1} := by
    calc
      _ = Fintype.card {x : (Fin k → Bool) × ((Fin l → Bool) × γ) //
          P x.1 ∧ Q x.2.1} :=
        Fintype.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
      _ = _ := by
        rw [Fintype.card_congr (Equiv.subtypeProdEquivProd
          (p := P) (q := fun y : (Fin l → Bool) × γ => Q y.1)), Fintype.card_prod]
  have hnum' : Fintype.card {x : (Fin l → Bool) × γ // Q x.1} =
      Fintype.card {b : Fin l → Bool // Q b} * Fintype.card γ :=
    uniform_product_fst_card Q
  have hden : Fintype.card RecordLocalSeed =
      Fintype.card (Fin k → Bool) *
        (Fintype.card (Fin l → Bool) * Fintype.card γ) := by
    rw [Fintype.card_congr E, Fintype.card_prod, Fintype.card_prod]
  have hbitsP : Fintype.card (Fin k → Bool) = 2 ^ k := by simp [Fintype.card_fun]
  have hbitsQ : Fintype.card (Fin l → Bool) = 2 ^ l := by simp [Fintype.card_fun]
  rw [hnum, hnum', hden, hP, hQ, hbitsP, hbitsQ]
  push_cast
  have hγ : Nonempty γ := by
    obtain ⟨r⟩ := (inferInstance : Nonempty RecordLocalSeed)
    exact ⟨(E r).2.2⟩
  have hγcard : (Fintype.card γ : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr hγ).ne'
  field_simp [hγcard]
  <;> ring

def recordSharedBranchTranspose : RecordSharedSeed ≃
    (Fin 1 → Bool) × ((Fin 25 → Bool) × Bool) where
  toFun s := (s.2.1, (s.1, s.2.2))
  invFun x := (x.2.1, (x.1, x.2.2))
  left_inv := by intro s; cases s; rfl
  right_inv := by intro x; cases x; rfl

theorem record_shared_branch_frequency :
    (Fintype.card {s : RecordSharedSeed //
      recordBitCode (recordSharedBranchTranspose s).1 < 1} : ℝ) /
        (Fintype.card RecordSharedSeed : ℝ) = ((1 : ℕ) : ℝ) / (2 ^ 1) := by
  exact product_bitCode_threshold_probability (k := 1) (α := RecordSharedSeed)
    (γ := (Fin 25 → Bool) × Bool) recordSharedBranchTranspose 1 (by norm_num)

theorem record_shared_half_branch_frequency :
    (Fintype.card {s : RecordSharedSeed //
      recordBitCode (recordSharedBranchTranspose s).1 < 1} : ℝ) /
        (Fintype.card RecordSharedSeed : ℝ) = 1 / 2 := by
  have h := product_bitCode_threshold_probability (k := 1) (α := RecordSharedSeed)
    (γ := (Fin 25 → Bool) × Bool) recordSharedBranchTranspose 1 (by norm_num)
  rw [h]
  norm_num

theorem record_shared_phase_threshold_frequency (m : ℕ) (hm : m ≤ 2 ^ 25) :
    (Fintype.card {s : RecordSharedSeed // recordBitCode s.1 < m} : ℝ) /
        (Fintype.card RecordSharedSeed : ℝ) = (m : ℝ) / (2 ^ 25) := by
  exact product_bitCode_threshold_probability (k := 25) (α := RecordSharedSeed)
    (γ := (Fin 1 → Bool) × Bool) (Equiv.refl RecordSharedSeed) m hm

theorem record_d_block_count :
    (Finset.univ.filter (fun b : Fin 8 → Bool => recordBitCode b < 131)).card = 131 := by
  exact recordBitCode_lt_card 8 131 (by norm_num)

/-- The D threshold expressed through the joint D/C coordinate decomposition. -/
theorem record_local_d_dc_threshold_probability :
    (Fintype.card {r : RecordLocalSeed //
      recordBitCode (recordLocalDCTranspose r).1 < 131} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = (131 : ℝ) / 256 := by
  rw [recordLocal_transposed_threshold_probability recordLocalDCTranspose 131 (by norm_num)]
  norm_num

theorem record_local_d_threshold_probability :
    (Fintype.card {r : RecordLocalSeed // recordBitCode (recordLocalDTranspose r).1 < 131} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = (131 : ℝ) / 256 := by
  convert recordLocal_transposed_threshold_probability recordLocalDTranspose 131 (by norm_num) using 1 <;> norm_num

theorem record_seed_first_local_d_threshold_probability (n : ℕ) :
    (Fintype.card {r : RecordSeed (n + 1) //
      recordBitCode (recordLocalDTranspose (recordSeedFirstLocalEquiv n r).1).1 < 131} : ℝ) /
        (Fintype.card (RecordSeed (n + 1)) : ℝ) = (131 : ℝ) / 256 := by
  classical
  let p : RecordLocalSeed → Prop := fun r =>
    recordBitCode (recordLocalDTranspose r).1 < 131
  change (Fintype.card {r : RecordSeed (n + 1) // p (recordSeedFirstLocalEquiv n r).1} : ℝ) /
      (Fintype.card (RecordSeed (n + 1)) : ℝ) = (131 : ℝ) / 256
  have hnum : Fintype.card {r : RecordSeed (n + 1) // p (recordSeedFirstLocalEquiv n r).1} =
      Fintype.card {x : RecordLocalSeed × RecordSeed n // p x.1} :=
    Fintype.card_congr ((recordSeedFirstLocalEquiv n).subtypeEquiv (fun _ => Iff.rfl))
  have hnum' : Fintype.card {x : RecordLocalSeed × RecordSeed n // p x.1} =
      Fintype.card {r : RecordLocalSeed // p r} * Fintype.card (RecordSeed n) :=
    uniform_product_fst_card p
  have hden : Fintype.card (RecordSeed (n + 1)) =
      Fintype.card RecordLocalSeed * Fintype.card (RecordSeed n) := by
    rw [Fintype.card_congr (recordSeedFirstLocalEquiv n), Fintype.card_prod]
  rw [hnum, hnum', hden]
  have hn : (Fintype.card (RecordSeed n) : ℝ) ≠ 0 := by positivity
  calc
    _ = (Fintype.card {r : RecordLocalSeed // p r} : ℝ) /
        (Fintype.card RecordLocalSeed : ℝ) := by
      push_cast
      let A := Fintype.card {r : RecordLocalSeed // p r}
      let B := Fintype.card (RecordSeed n)
      let C := Fintype.card RecordLocalSeed
      change ((A : ℝ) * (B : ℝ)) / ((C : ℝ) * (B : ℝ)) =
        (A : ℝ) / (C : ℝ)
      have hB : (B : ℝ) ≠ 0 := hn
      field_simp [hB]
      <;> ring
    _ = (131 : ℝ) / 256 := by
      simpa only [p] using record_local_d_threshold_probability

theorem record_c_block_count :
    (Finset.univ.filter (fun b : Fin 18 → Bool => recordBitCode b < 31840)).card = 31840 := by
  exact recordBitCode_lt_card 18 31840 (by norm_num)

theorem record_t_block_count :
    (Finset.univ.filter (fun b : Fin 18 → Bool => recordBitCode b < 31840)).card = 31840 := by
  exact recordBitCode_lt_card 18 31840 (by norm_num)

theorem record_branch_block_count :
    (Finset.univ.filter (fun b : Fin 18 → Bool => recordBitCode b < 31840)).card = 31840 := by
  exact recordBitCode_lt_card 18 31840 (by norm_num)

theorem record_local_c_threshold_probability :
    (Fintype.card {r : RecordLocalSeed // recordBitCode (recordLocalCTranspose r).1 < 31840} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = (31840 : ℝ) / 262144 := by
  convert recordLocal_transposed_threshold_probability recordLocalCTranspose 31840 (by norm_num)
    using 1 <;> norm_num

theorem record_local_t_threshold_probability :
    (Fintype.card {r : RecordLocalSeed // recordBitCode (recordLocalTTranspose r).1 < 31840} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = (31840 : ℝ) / 262144 := by
  convert recordLocal_transposed_threshold_probability recordLocalTTranspose 31840 (by norm_num)
    using 1 <;> norm_num

theorem record_local_d_c_joint_probability :
    (Fintype.card {r : RecordLocalSeed //
      recordBitCode (recordLocalDCTranspose r).1 < 131 ∧
        recordBitCode (recordLocalDCTranspose r).2.1 < 31840} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        ((131 : ℝ) / 256) * ((31840 : ℝ) / 262144) := by
  convert recordLocal_two_transposed_threshold_probability recordLocalDCTranspose 131 31840
      (by norm_num) (by norm_num) using 1 <;> norm_num

/-- The two independent 18-bit C/T coordinates have the exact joint threshold frequency.
This is the local event needed when classifying both sampled-stream witness masks together. -/
theorem record_local_c_t_joint_probability :
    (Fintype.card {r : RecordLocalSeed //
      recordBitCode (recordLocalCTTranspose r).1 < 31840 ∧
        recordBitCode (recordLocalCTTranspose r).2.1 < 31840} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        ((31840 : ℝ) / 262144) * ((31840 : ℝ) / 262144) := by
  convert recordLocal_two_transposed_threshold_probability recordLocalCTTranspose 31840 31840
      (by norm_num) (by norm_num) using 1 <;> norm_num

/-- Exact probability that the D and C codes both fall in their upper tails. -/
theorem record_local_d_c_upper_tail_probability :
    (Fintype.card {r : RecordLocalSeed //
      131 ≤ recordBitCode (recordLocalDCTranspose r).1 ∧
      31840 ≤ recordBitCode (recordLocalDCTranspose r).2.1} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        ((125 : ℝ) / 256) * ((230304 : ℝ) / 262144) := by
  have hD : Fintype.card {b : Fin 8 → Bool // 131 ≤ recordBitCode b} = 125 := by
    rw [Fintype.card_subtype]
    simpa using recordBitCode_ge_card 8 131 (by norm_num)
  have hC : Fintype.card {b : Fin 18 → Bool // 31840 ≤ recordBitCode b} = 230304 := by
    rw [Fintype.card_subtype]
    simpa using recordBitCode_ge_card 18 31840 (by norm_num)
  convert recordLocal_two_transposed_event_probability recordLocalDCTranspose
      (fun b => 131 ≤ recordBitCode b) (fun b => 31840 ≤ recordBitCode b)
      125 230304 hD hC using 1 <;> norm_num [recordLocalDCTranspose]

/-- The exact probability of avoiding both local masks, stated in the predicate form used by
role assignments. -/
theorem record_local_d_c_avoid_probability :
    (Fintype.card {r : RecordLocalSeed //
      ¬ recordBitCode (recordLocalDCTranspose r).1 < 131 ∧
      ¬ recordBitCode (recordLocalDCTranspose r).2.1 < 31840} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        ((125 : ℝ) / 256) * ((230304 : ℝ) / 262144) := by
  convert record_local_d_c_upper_tail_probability using 1 <;>
    simp only [Nat.not_lt]

/-- The D threshold under its individual transpose has the same count as the joint view. -/
theorem record_local_d_role_probability :
    (Fintype.card {r : RecordLocalSeed //
      recordBitCode (recordLocalDTranspose r).1 < 131} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = (131 : ℝ) / 256 := by
  have he : Fintype.card {r : RecordLocalSeed //
      recordBitCode (recordLocalDTranspose r).1 < 131} =
      Fintype.card {r : RecordLocalSeed //
        recordBitCode (recordLocalDCTranspose r).1 < 131} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl RecordLocalSeed) (fun _ => Iff.rfl)
  rw [he]
  exact record_local_d_dc_threshold_probability

/-- The separate D and C transpositions present the same two tested bit blocks as the
joint transpose. This transports the avoidance count to the role predicates used downstream. -/
theorem record_local_d_c_role_avoid_probability :
    (Fintype.card {r : RecordLocalSeed //
      ¬ recordBitCode (recordLocalDTranspose r).1 < 131 ∧
      ¬ recordBitCode (recordLocalCTranspose r).1 < 31840} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        ((125 : ℝ) / 256) * ((230304 : ℝ) / 262144) := by
  have he : Fintype.card {r : RecordLocalSeed //
      ¬ recordBitCode (recordLocalDTranspose r).1 < 131 ∧
      ¬ recordBitCode (recordLocalCTranspose r).1 < 31840} =
      Fintype.card {r : RecordLocalSeed //
        ¬ recordBitCode (recordLocalDCTranspose r).1 < 131 ∧
        ¬ recordBitCode (recordLocalDCTranspose r).2.1 < 31840} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl RecordLocalSeed) (fun _ => Iff.rfl)
  rw [he]
  exact record_local_d_c_avoid_probability

private theorem finite_complement_frequency {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] [DecidablePred (fun x => ¬ P x)] :
    (Fintype.card {x // ¬ P x} : ℝ) / (Fintype.card α : ℝ) =
      1 - (Fintype.card {x // P x} : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  have hsum : (Fintype.card {x // P x} : ℝ) +
      (Fintype.card {x // ¬ P x} : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast (by simpa [Fintype.card_subtype] using hpart)
  have hden : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty α›).ne'
  have hdiv := congrArg (fun z : ℝ => z / (Fintype.card α : ℝ)) hsum
  rw [add_div, div_self hden] at hdiv
  linarith

/-- Complementary residual-cover frequency for the individual D/C role transposes. -/
theorem record_local_d_c_role_cover_probability :
    (Fintype.card {r : RecordLocalSeed // ¬ (
      ¬ recordBitCode (recordLocalDTranspose r).1 < 131 ∧
      ¬ recordBitCode (recordLocalCTranspose r).1 < 31840)} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        1 - ((125 : ℝ) / 256) * ((230304 : ℝ) / 262144) := by
  have h := finite_complement_frequency
    (fun r : RecordLocalSeed =>
      ¬ recordBitCode (recordLocalDTranspose r).1 < 131 ∧
      ¬ recordBitCode (recordLocalCTranspose r).1 < 31840)
  rw [record_local_d_c_role_avoid_probability] at h
  exact h

/-- Exact probability of the residual condition, expressed as failure to avoid both masks. -/
theorem record_local_d_c_cover_probability :
    (Fintype.card {r : RecordLocalSeed // ¬ (
      ¬ recordBitCode (recordLocalDCTranspose r).1 < 131 ∧
      ¬ recordBitCode (recordLocalDCTranspose r).2.1 < 31840)} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        1 - ((125 : ℝ) / 256) * ((230304 : ℝ) / 262144) := by
  have h := finite_complement_frequency
    (fun r : RecordLocalSeed =>
      ¬ recordBitCode (recordLocalDCTranspose r).1 < 131 ∧
      ¬ recordBitCode (recordLocalDCTranspose r).2.1 < 31840)
  rw [record_local_d_c_avoid_probability] at h
  exact h

 theorem record_local_card : Fintype.card RecordLocalSeed = 2 ^ 53 := by
  simp only [RecordLocalSeed, Fintype.card_prod]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  -- The five independent blocks have 1, 8, 8, 18, and 18 bits.
  norm_num [← Nat.pow_add]

theorem record_shared_card : Fintype.card RecordSharedSeed = 2 ^ 27 := by
  simp only [RecordSharedSeed, Fintype.card_prod]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num [← Nat.pow_add]

theorem record_seed_card (n : ℕ) : Fintype.card (RecordSeed n) = 2 ^ (53 * n + 27) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    record_local_card, record_shared_card, ← Nat.pow_mul, ← Nat.pow_add]


/-- The exact fair-bit seed is bijective with the block layout. -/
noncomputable def recordSeedEquiv (n : ℕ) :
    Seed (53 * n + 27) ≃ RecordSeed n :=
  Fintype.equivOfCardEq (by
    rw [record_seed_card]
    simp [Seed])

noncomputable def recordFairSeedMeasure (n : ℕ) : Measure (Seed (53 * n + 27)) :=
  bernoulliSeedLaw (fun _ => (1 / 2 : ℝ)) (by intro; norm_num) (by intro; norm_num)

/-- The leaderboard's explicit fair-bit law is exactly the record seed product law. -/
theorem recordFairSeedMeasure_eq_explicit (n : ℕ) :
    recordFairSeedMeasure n =
      bernoulliSeedLaw (fun _ : Fin (53 * n + 27) => (1 / 2 : ℝ))
        (by intro; norm_num) (by intro; norm_num) := rfl

instance recordFairSeedMeasure_probability (n : ℕ) :
    IsProbabilityMeasure (recordFairSeedMeasure n) := by
  unfold recordFairSeedMeasure
  infer_instance

theorem recordFairSeed_integral (n : ℕ) (f : RecordSeed n → ℝ) :
    (∫ r, f (recordSeedEquiv n r) ∂recordFairSeedMeasure n) =
      bitsExpectation (fun _ : Fin (53 * n + 27) => (1 / 2 : ℝ)) Finset.univ
        (fun S => f (recordSeedEquiv n (setSeed S))) := by
  exact integral_bernoulliSeedLaw (fun _ : Fin (53 * n + 27) => (1 / 2 : ℝ))
    (by intro; norm_num) (by intro; norm_num) (fun r => f (recordSeedEquiv n r))

theorem recordFairSeed_event_probability (n : ℕ) (event : RecordSeed n → Prop)
    [DecidablePred event] :
    (∫ r, if event (recordSeedEquiv n r) then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
      ((Finset.univ.filter (fun b : Fin (53 * n + 27) → Bool =>
        event (recordSeedEquiv n b))).card : ℝ) / (2 ^ (53 * n + 27)) := by
  rw [recordFairSeed_integral n (fun x => if event x then (1 : ℝ) else 0)]
  have hset (S : Finset (Fin (53 * n + 27))) :
      setSeed S = recordBitsOfSet S := by
    funext i
    simp [setSeed, recordBitsOfSet, recordSetSeedEquiv]
  convert (fair_bitBlock_event_probability (53 * n + 27)
    (fun b : Fin (53 * n + 27) → Bool => event (recordSeedEquiv n b))) using 1
  · congr 2

theorem recordFairSeed_singleton_probability (n : ℕ) (x : RecordSeed n)
    [DecidableEq (RecordSeed n)] :
    (∫ r, if recordSeedEquiv n r = x then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
      1 / (2 ^ (53 * n + 27) : ℝ) := by
  classical
  rw [recordFairSeed_event_probability n (fun y => y = x)]
  have hc : (Finset.univ.filter (fun b : Fin (53 * n + 27) → Bool =>
      recordSeedEquiv n b = x)).card = ({()} : Finset Unit).card := by
    apply Finset.card_bij (fun _ _ => ())
    · intro b hb
      simp
    · intro a ha b hb h
      exact (recordSeedEquiv n).injective
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    · intro u hu
      have hu' : u = () := by simpa using hu
      subst u
      refine ⟨(recordSeedEquiv n).symm x, ?_, rfl⟩
      simp
  rw [hc]
  norm_num

theorem uniform_product_event_probability {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] :
    (Fintype.card {x : α × β // p x.1 ∧ q x.2} : ℝ) /
        (Fintype.card (α × β) : ℝ) =
      ((Fintype.card {x // p x} : ℝ) / (Fintype.card α : ℝ)) *
        ((Fintype.card {x // q x} : ℝ) / (Fintype.card β : ℝ)) := by
  have hnum : Fintype.card {x : α × β // p x.1 ∧ q x.2} =
      Fintype.card {x // p x} * Fintype.card {x // q x} := by
    rw [Fintype.card_congr Equiv.subtypeProdEquivProd, Fintype.card_prod]
  rw [Fintype.card_prod, hnum]
  have ha : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty α›).ne'
  have hb : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ‹Nonempty β›).ne'
  field_simp
  norm_cast
  <;> ring

/-- A predicate on all per-label 53-bit blocks is independent of an arbitrary event on the
27 shared bits: the exact frequency factors between the local-layout and shared-seed spaces. -/
theorem record_seed_local_shared_independent (n : ℕ)
    (pLocal : (Fin n → RecordLocalSeed) → Prop) [DecidablePred pLocal]
    (pShared : RecordSharedSeed → Prop) [DecidablePred pShared] :
    (Fintype.card {r : RecordSeed n // pLocal r.1 ∧ pShared r.2} : ℝ) /
      (Fintype.card (RecordSeed n) : ℝ) =
      ((Fintype.card {x : Fin n → RecordLocalSeed // pLocal x} : ℝ) /
        (Fintype.card (Fin n → RecordLocalSeed) : ℝ)) *
      ((Fintype.card {x : RecordSharedSeed // pShared x} : ℝ) /
        (Fintype.card RecordSharedSeed : ℝ)) := by
  change (Fintype.card {r : (Fin n → RecordLocalSeed) × RecordSharedSeed //
      pLocal r.1 ∧ pShared r.2} : ℝ) /
      (Fintype.card ((Fin n → RecordLocalSeed) × RecordSharedSeed) : ℝ) = _
  exact uniform_product_event_probability pLocal pShared

theorem recordFairSeed_integral_uniform_layout (n : ℕ) (f : RecordSeed n → ℝ) :
    (∫ r, f (recordSeedEquiv n r) ∂recordFairSeedMeasure n) =
      (∑ x : RecordSeed n, f x) / (Fintype.card (RecordSeed n) : ℝ) := by
  rw [recordFairSeed_integral]
  let k := 53 * n + 27
  have hw (S : Finset (Fin k)) (hS : S ∈ Finset.univ.powerset) :
      bitsWeight (fun _ : Fin k => (1 / 2 : ℝ)) Finset.univ S = (1 / 2 : ℝ) ^ k := by
    unfold bitsWeight
    calc
      _ = ∏ _x ∈ Finset.univ, (1 / 2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro x hx
        split_ifs <;> norm_num
      _ = (1 / 2 : ℝ) ^ k := by simp
  have hbits :
      (∑ S ∈ Finset.univ.powerset,
        bitsWeight (fun _ : Fin k => (1 / 2 : ℝ)) Finset.univ S *
          f (recordSeedEquiv n (setSeed S))) =
        (1 / 2 : ℝ) ^ k * ∑ b : Seed k, f (recordSeedEquiv n b) := by
    calc
      _ = ∑ S ∈ Finset.univ.powerset,
          (1 / 2 : ℝ) ^ k * f (recordSeedEquiv n (setSeed S)) := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [hw S hS]
      _ = (1 / 2 : ℝ) ^ k *
          ∑ S ∈ Finset.univ.powerset, f (recordSeedEquiv n (setSeed S)) := by
        rw [Finset.mul_sum]
      _ = (1 / 2 : ℝ) ^ k * ∑ b : Seed k, f (recordSeedEquiv n b) := by
        congr 1
        rw [Finset.powerset_univ]
        have hset (S : Finset (Fin k)) : setSeed S = recordSetSeedEquiv k S := by
          funext i
          rfl
        calc
          _ = ∑ S : Finset (Fin k), f (recordSeedEquiv n (recordSetSeedEquiv k S)) := by
            apply Finset.sum_congr rfl
            intro S hS
            rw [← hset S]
          _ = ∑ b : Seed k, f (recordSeedEquiv n b) :=
            (recordSetSeedEquiv k).sum_comp (fun b => f (recordSeedEquiv n b))
  have hlayout :
      (∑ b : Seed k, f (recordSeedEquiv n b)) = ∑ x : RecordSeed n, f x := by
    exact (recordSeedEquiv n).sum_comp f
  unfold bitsExpectation
  rw [hbits, hlayout]
  have hcard : (Fintype.card (RecordSeed n) : ℝ) = (2 : ℝ) ^ k := by
    rw [record_seed_card]
    dsimp [k]
    norm_cast
  have hpow : (1 / 2 : ℝ) ^ k =
      1 / (Fintype.card (RecordSeed n) : ℝ) := by
    rw [hcard, div_pow]
    norm_num
  rw [hpow]
  ring

/-- Exact expectation factorization for arbitrary real-valued functions of the local and shared
seed blocks. Unlike the event-only frequency lemma, this retains weights on both blocks. -/
theorem recordFairSeed_local_shared_weighted_factorization (n : ℕ)
    (f : (Fin n → RecordLocalSeed) → ℝ) (g : RecordSharedSeed → ℝ) :
    (∫ r, f (recordSeedEquiv n r).1 * g (recordSeedEquiv n r).2
      ∂recordFairSeedMeasure n) =
      ((∑ x : Fin n → RecordLocalSeed, f x) /
        (Fintype.card (Fin n → RecordLocalSeed) : ℝ)) *
      ((∑ y : RecordSharedSeed, g y) /
        (Fintype.card RecordSharedSeed : ℝ)) := by
  rw [recordFairSeed_integral_uniform_layout n (fun x : RecordSeed n => f x.1 * g x.2)]
  change
    (∑ x : (Fin n → RecordLocalSeed) × RecordSharedSeed, f x.1 * g x.2) /
      (Fintype.card ((Fin n → RecordLocalSeed) × RecordSharedSeed) : ℝ) = _
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  have hsum :
      (∑ x : Fin n → RecordLocalSeed, ∑ y : RecordSharedSeed, f x * g y) =
        (∑ x : Fin n → RecordLocalSeed, f x) *
          (∑ y : RecordSharedSeed, g y) := by
    calc
      _ = ∑ x : Fin n → RecordLocalSeed, f x *
          (∑ y : RecordSharedSeed, g y) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
      _ = _ := by rw [Finset.sum_mul]
  rw [hsum]
  have hlocal : (Fintype.card (Fin n → RecordLocalSeed) : ℝ) ≠ 0 := by
    have hnat : Fintype.card (Fin n → RecordLocalSeed) ≠ 0 :=
      (Nat.ne_of_gt (Fintype.card_pos_iff.mpr inferInstance))
    exact_mod_cast hnat
  have hshared : (Fintype.card RecordSharedSeed : ℝ) ≠ 0 := by
    have hnat : Fintype.card RecordSharedSeed ≠ 0 :=
      (Nat.ne_of_gt (Fintype.card_pos_iff.mpr inferInstance))
    exact_mod_cast hnat
  push_cast [Fintype.card_prod]
  field_simp [hlocal, hshared]

/-- For an arbitrary observable depending on both the local and shared seed blocks, its fair-seed
expectation is the average of its shared-coordinate slices. -/
theorem recordFairSeed_local_shared_slice_average (n : ℕ)
    (payoff : (Fin n → RecordLocalSeed) → RecordSharedSeed → ℝ) :
    (∫ r, payoff (recordSeedEquiv n r).1 (recordSeedEquiv n r).2
      ∂recordFairSeedMeasure n) =
      (∑ y : RecordSharedSeed, ∑ x : Fin n → RecordLocalSeed, payoff x y) /
        ((Fintype.card (Fin n → RecordLocalSeed) : ℝ) *
          (Fintype.card RecordSharedSeed : ℝ)) := by
  rw [recordFairSeed_integral_uniform_layout n
    (fun z : RecordSeed n => payoff z.1 z.2)]
  change
    (∑ z : (Fin n → RecordLocalSeed) × RecordSharedSeed, payoff z.1 z.2) /
      (Fintype.card ((Fin n → RecordLocalSeed) × RecordSharedSeed) : ℝ) = _
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  rw [Finset.sum_comm]
  push_cast
  rfl

/-- Exact branch-event decomposition for a jointly local/shared payoff: the event restricts the
shared-coordinate sum, while the payoff may still depend on every seed coordinate. -/
theorem recordFairSeed_shared_event_slice_average (n : ℕ)
    (event : RecordSharedSeed → Prop) [DecidablePred event]
    (payoff : (Fin n → RecordLocalSeed) → RecordSharedSeed → ℝ) :
    (∫ r, if event (recordSeedEquiv n r).2 then
        payoff (recordSeedEquiv n r).1 (recordSeedEquiv n r).2 else 0
      ∂recordFairSeedMeasure n) =
      (∑ y : RecordSharedSeed, ∑ x : Fin n → RecordLocalSeed,
        if event y then payoff x y else 0) /
        ((Fintype.card (Fin n → RecordLocalSeed) : ℝ) *
          (Fintype.card RecordSharedSeed : ℝ)) := by
  exact recordFairSeed_local_shared_slice_average n
    (fun x y => if event y then payoff x y else 0)

/-- Under the exact fair `53n+27`-bit layout, every event on all local blocks factors from an
arbitrary event on the shared phase/branch/parity block. -/
theorem recordFairSeed_local_shared_independent (n : ℕ)
    (pLocal : (Fin n → RecordLocalSeed) → Prop) [DecidablePred pLocal]
    (pShared : RecordSharedSeed → Prop) [DecidablePred pShared] :
    (∫ r, if pLocal (recordSeedEquiv n r).1 ∧ pShared (recordSeedEquiv n r).2
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
      ((Fintype.card {x : Fin n → RecordLocalSeed // pLocal x} : ℝ) /
        (Fintype.card (Fin n → RecordLocalSeed) : ℝ)) *
      ((Fintype.card {x : RecordSharedSeed // pShared x} : ℝ) /
        (Fintype.card RecordSharedSeed : ℝ)) := by
  rw [recordFairSeed_integral_uniform_layout n
    (fun x : RecordSeed n => if pLocal x.1 ∧ pShared x.2 then (1 : ℝ) else 0)]
  have hsum :
      (∑ x : RecordSeed n, if pLocal x.1 ∧ pShared x.2 then (1 : ℝ) else 0) =
        Fintype.card {x : RecordSeed n // pLocal x.1 ∧ pShared x.2} := by
    classical
    simp [Fintype.card_subtype]
  rw [hsum]
  exact record_seed_local_shared_independent n pLocal pShared

/-- The branch block's half-threshold event has probability one half under the full fair
record seed; it factors from all local blocks. -/
theorem recordFairSeed_shared_half_branch_probability (n : ℕ) :
    (∫ r, if recordBitCode
      (recordSharedBranchTranspose (recordSeedEquiv n r).2).1 < 1
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) = 1 / 2 := by
  let pShared : RecordSharedSeed → Prop := fun s =>
    recordBitCode (recordSharedBranchTranspose s).1 < 1
  have hind := recordFairSeed_local_shared_independent n
    (fun _ : Fin n → RecordLocalSeed => True) pShared
  have hlocal : (Fintype.card {x : Fin n → RecordLocalSeed // True} : ℝ) /
      (Fintype.card (Fin n → RecordLocalSeed) : ℝ) = 1 := by
    rw [Fintype.card_subtype_true]
    exact div_self (by positivity)
  have hchange : (∫ r, if pShared (recordSeedEquiv n r).2
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
      (Fintype.card {s : RecordSharedSeed // pShared s} : ℝ) /
        (Fintype.card RecordSharedSeed : ℝ) := by
    rw [hlocal, one_mul] at hind
    simpa only [true_and] using hind
  simpa only [pShared] using hchange.trans record_shared_half_branch_frequency

/-- Any local real-valued statistic has exactly half its mean on the shared branch-threshold
halfspace. This is a weighted independence statement, not just a probability of events. -/
theorem recordFairSeed_local_weighted_half_branch (n : ℕ)
    (f : (Fin n → RecordLocalSeed) → ℝ) :
    (∫ r, f (recordSeedEquiv n r).1 *
      (if recordBitCode (recordSharedBranchTranspose (recordSeedEquiv n r).2).1 < 1
        then (1 : ℝ) else 0) ∂recordFairSeedMeasure n) =
      ((∑ x : Fin n → RecordLocalSeed, f x) /
        (Fintype.card (Fin n → RecordLocalSeed) : ℝ)) * (1 / 2) := by
  let pShared : RecordSharedSeed → Prop := fun s =>
    recordBitCode (recordSharedBranchTranspose s).1 < 1
  let g : RecordSharedSeed → ℝ := fun s => if pShared s then 1 else 0
  have hsum : (∑ y : RecordSharedSeed, g y) =
      Fintype.card {s : RecordSharedSeed // pShared s} := by
    classical
    change (∑ y ∈ (Finset.univ : Finset RecordSharedSeed),
      if pShared y then (1 : ℝ) else 0) = _
    rw [Finset.sum_boole]
    rw [Fintype.card_of_subtype (Finset.univ.filter pShared)
      (by intro s; simp)]
  have hmean : (∑ y : RecordSharedSeed, g y) /
      (Fintype.card RecordSharedSeed : ℝ) = 1 / 2 := by
    rw [hsum]
    exact record_shared_half_branch_frequency
  rw [recordFairSeed_local_shared_weighted_factorization n f g, hmean]

/-- Simultaneous local events at every label have the exact product probability. -/
theorem record_seed_all_local_predicate_probability (n : ℕ)
    (p : RecordLocalSeed → Prop) [DecidablePred p] (q : ℝ)
    (hp : (Fintype.card {x : RecordLocalSeed // p x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = q) :
    (Fintype.card {r : RecordSeed n // ∀ e, p (r.1 e)} : ℝ) /
      (Fintype.card (RecordSeed n) : ℝ) = q ^ n := by
  classical
  let P : (Fin n → RecordLocalSeed) → Prop := fun f => ∀ e, p (f e)
  have hnum : Fintype.card {r : RecordSeed n // P r.1} =
      Fintype.card {f : Fin n → RecordLocalSeed // ∀ e, p (f e)} *
        Fintype.card RecordSharedSeed := uniform_product_fst_card P
  have hpi : Fintype.card {f : Fin n → RecordLocalSeed // ∀ e, p (f e)} =
      (Fintype.card {x : RecordLocalSeed // p x} : ℕ) ^ n := by
    calc
      _ = Fintype.card (Fin n → {x : RecordLocalSeed // p x}) :=
        Fintype.card_congr (recordLocalPiSubtypeEquiv n p)
      _ = _ := by simp [Fintype.card_fun, Fintype.card_fin]
  have hden : Fintype.card (RecordSeed n) =
      Fintype.card RecordLocalSeed ^ n * Fintype.card RecordSharedSeed := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [hnum, hpi, hden]
  push_cast
  let A := Fintype.card {x : RecordLocalSeed // p x}
  let B := Fintype.card RecordSharedSeed
  let C := Fintype.card RecordLocalSeed
  have hB : (B : ℝ) ≠ 0 := by positivity
  calc
    ((A : ℝ) ^ n * (B : ℝ)) / ((C : ℝ) ^ n * (B : ℝ)) =
        ((A : ℝ) / (C : ℝ)) ^ n := by field_simp [hB] <;> ring
    _ = q ^ n := by rw [hp]

/-- Coordinatewise predicates on all local blocks have the product of their individual
frequencies, including when the local event depends on the coordinate. -/
theorem record_seed_indexed_local_predicate_probability (n : ℕ)
    (p : Fin n → RecordLocalSeed → Prop) [∀ e, DecidablePred (p e)]
    (q : Fin n → ℝ)
    (hp : ∀ e, (Fintype.card {x : RecordLocalSeed // p e x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = q e) :
    (Fintype.card {r : RecordSeed n // ∀ e, p e (r.1 e)} : ℝ) /
      (Fintype.card (RecordSeed n) : ℝ) = ∏ e, q e := by
  classical
  let P : (Fin n → RecordLocalSeed) → Prop := fun f => ∀ e, p e (f e)
  have hnum : Fintype.card {r : RecordSeed n // P r.1} =
      Fintype.card {f : Fin n → RecordLocalSeed // ∀ e, p e (f e)} *
        Fintype.card RecordSharedSeed := uniform_product_fst_card P
  have hpi : Fintype.card {f : Fin n → RecordLocalSeed // ∀ e, p e (f e)} =
      ∏ e, Fintype.card {x : RecordLocalSeed // p e x} := by
    calc
      _ = Fintype.card ((e : Fin n) → {x : RecordLocalSeed // p e x}) :=
        Fintype.card_congr (recordLocalPiDependentSubtypeEquiv p)
      _ = _ := Fintype.card_pi
  have hden : Fintype.card (RecordSeed n) =
      Fintype.card RecordLocalSeed ^ n * Fintype.card RecordSharedSeed := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [hnum, hpi, hden]
  push_cast
  let B := Fintype.card RecordSharedSeed
  let C := Fintype.card RecordLocalSeed
  have hB : (B : ℝ) ≠ 0 := by positivity
  have hC : ∏ e : Fin n, (Fintype.card RecordLocalSeed : ℝ) =
      (Fintype.card RecordLocalSeed : ℝ) ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    (∏ e, (Fintype.card {x : RecordLocalSeed // p e x} : ℝ)) * (B : ℝ) /
      ((C : ℝ) ^ n * (B : ℝ)) =
        (∏ e, (Fintype.card {x : RecordLocalSeed // p e x} : ℝ)) /
          (∏ e, (Fintype.card RecordLocalSeed : ℝ)) := by
          rw [← hC]
          exact mul_div_mul_right _ _ hB
    _ = ∏ e, (Fintype.card {x : RecordLocalSeed // p e x} : ℝ) /
          (Fintype.card RecordLocalSeed : ℝ) :=
        (Finset.prod_div_distrib _ _).symm
    _ = ∏ e, q e := Finset.prod_congr rfl (fun e _ => hp e)

/-- The fair seed probability of a labelwise predicate is the product of its local frequencies. -/
theorem recordFairSeed_all_local_predicate_probability (n : ℕ)
    (p : RecordLocalSeed → Prop) [DecidablePred p] (q : ℝ)
    (hp : (Fintype.card {x : RecordLocalSeed // p x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = q) :
    (∫ r, if (∀ e, p ((recordSeedEquiv n r).1 e)) then (1 : ℝ) else 0
      ∂recordFairSeedMeasure n) = q ^ n := by
  rw [recordFairSeed_integral_uniform_layout n
    (fun x : RecordSeed n => if (∀ e, p (x.1 e)) then (1 : ℝ) else 0)]
  calc
    (∑ x : RecordSeed n, if (∀ e, p (x.1 e)) then (1 : ℝ) else 0) /
        (Fintype.card (RecordSeed n) : ℝ) =
      (Fintype.card {x : RecordSeed n // ∀ e, p (x.1 e)} : ℝ) /
        (Fintype.card (RecordSeed n) : ℝ) := by
          congr 1
          simp [Fintype.card_subtype]
    _ = q ^ n := record_seed_all_local_predicate_probability n p q hp

/-- The decoded full seed is a product law for arbitrary coordinate-dependent local events. -/
theorem recordFairSeed_indexed_local_predicate_probability (n : ℕ)
    (p : Fin n → RecordLocalSeed → Prop) [∀ e, DecidablePred (p e)]
    (q : Fin n → ℝ)
    (hp : ∀ e, (Fintype.card {x : RecordLocalSeed // p e x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = q e) :
    (∫ r, if (∀ e, p e ((recordSeedEquiv n r).1 e)) then (1 : ℝ) else 0
      ∂recordFairSeedMeasure n) = ∏ e, q e := by
  rw [recordFairSeed_integral_uniform_layout n
    (fun x : RecordSeed n => if (∀ e, p e (x.1 e)) then (1 : ℝ) else 0)]
  calc
    (∑ x : RecordSeed n, if (∀ e, p e (x.1 e)) then (1 : ℝ) else 0) /
        (Fintype.card (RecordSeed n) : ℝ) =
      (Fintype.card {x : RecordSeed n // ∀ e, p e (x.1 e)} : ℝ) /
        (Fintype.card (RecordSeed n) : ℝ) := by
          congr 1
          simp [Fintype.card_subtype]
    _ = ∏ e, q e := record_seed_indexed_local_predicate_probability n p q hp

/-- The first coordinate of the full finite seed has the marginal law of one local block. -/
theorem recordFairSeed_first_local_event_probability (n : ℕ)
    (p : RecordLocalSeed → Prop) [DecidablePred p] (q : ℝ)
    (hp : (Fintype.card {x : RecordLocalSeed // p x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = q) :
    (∫ r, if p ((recordSeedFirstLocalEquiv n (recordSeedEquiv (n + 1) r)).1)
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) = q := by
  rw [recordFairSeed_integral_uniform_layout (n + 1)
    (fun x : RecordSeed (n + 1) =>
      if p (recordSeedFirstLocalEquiv n x).1 then (1 : ℝ) else 0)]
  have hnum : Fintype.card {x : RecordSeed (n + 1) //
      p (recordSeedFirstLocalEquiv n x).1} =
      Fintype.card {x : RecordLocalSeed // p x} * Fintype.card (RecordSeed n) := by
    calc
      _ = Fintype.card {x : RecordLocalSeed × RecordSeed n // p x.1} :=
        Fintype.card_congr ((recordSeedFirstLocalEquiv n).subtypeEquiv (fun _ => Iff.rfl))
      _ = _ := uniform_product_fst_card p
  have hden : Fintype.card (RecordSeed (n + 1)) =
      Fintype.card RecordLocalSeed * Fintype.card (RecordSeed n) := by
    rw [Fintype.card_congr (recordSeedFirstLocalEquiv n), Fintype.card_prod]
  calc
    (∑ x : RecordSeed (n + 1),
        if p (recordSeedFirstLocalEquiv n x).1 then (1 : ℝ) else 0) /
        (Fintype.card (RecordSeed (n + 1)) : ℝ) =
      (Fintype.card {x : RecordSeed (n + 1) //
        p (recordSeedFirstLocalEquiv n x).1} : ℝ) /
        (Fintype.card (RecordSeed (n + 1)) : ℝ) := by
          congr 1
          simp [Fintype.card_subtype]
    _ = q := by
      rw [hnum, hden]
      push_cast
      let A := Fintype.card {x : RecordLocalSeed // p x}
      let B := Fintype.card (RecordSeed n)
      let C := Fintype.card RecordLocalSeed
      have hB : (B : ℝ) ≠ 0 := by positivity
      calc
        ((A : ℝ) * (B : ℝ)) / ((C : ℝ) * (B : ℝ)) =
            (A : ℝ) / (C : ℝ) := by field_simp [hB] <;> ring
        _ = q := hp

theorem recordFairSeed_first_local_d_event_probability (n : ℕ) :
    (∫ r, if recordBitCode
        (recordLocalDTranspose (recordSeedFirstLocalEquiv n (recordSeedEquiv (n + 1) r)).1).1 < 131
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) = (131 : ℝ) / 256 := by
  rw [recordFairSeed_integral_uniform_layout (n + 1)
    (fun x : RecordSeed (n + 1) =>
      if recordBitCode (recordLocalDTranspose (recordSeedFirstLocalEquiv n x).1).1 < 131
      then (1 : ℝ) else 0)]
  calc
    (∑ x : RecordSeed (n + 1),
        if recordBitCode (recordLocalDTranspose (recordSeedFirstLocalEquiv n x).1).1 < 131
        then (1 : ℝ) else 0) /
        (Fintype.card (RecordSeed (n + 1)) : ℝ) =
      (Fintype.card {x : RecordSeed (n + 1) //
        recordBitCode (recordLocalDTranspose (recordSeedFirstLocalEquiv n x).1).1 < 131} : ℝ) /
        (Fintype.card (RecordSeed (n + 1)) : ℝ) := by
          congr 1
          simp [Fintype.card_subtype]
    _ = (131 : ℝ) / 256 := record_seed_first_local_d_threshold_probability n

/-- Every coordinate of the fair seed has the same marginal for any predicate on its local bits. -/
theorem recordFairSeed_each_local_event_probability (n : ℕ)
    (e : Fin (n + 1)) (p : RecordLocalSeed → Prop) [DecidablePred p]
    (q : ℝ)
    (hp : (Fintype.card {x : RecordLocalSeed // p x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = q) :
    (∫ r, if p ((recordSeedEquiv (n + 1) r).1 e)
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) = q := by
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 e
  let ρ := recordSeedReindexEquiv (n + 1) σ
  let f : RecordSeed (n + 1) → ℝ := fun x => if p (x.1 0) then 1 else 0
  have hcoord (x : RecordSeed (n + 1)) : p ((ρ x).1 0) ↔ p (x.1 e) := by
    simp [ρ, recordSeedReindexEquiv, σ, Equiv.swap_apply_left]
  rw [recordFairSeed_integral_uniform_layout (n + 1)
    (fun x : RecordSeed (n + 1) => if p (x.1 e) then (1 : ℝ) else 0)]
  change (∑ x : RecordSeed (n + 1),
      if p (x.1 e) then (1 : ℝ) else 0) /
      (Fintype.card (RecordSeed (n + 1)) : ℝ) = q
  have hsum : (∑ x : RecordSeed (n + 1), if p (x.1 e) then (1 : ℝ) else 0) =
      ∑ x : RecordSeed (n + 1), f (ρ x) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [f, hcoord x]
  rw [hsum, (ρ).sum_comp f]
  rw [← recordFairSeed_integral_uniform_layout (n + 1) f]
  exact recordFairSeed_first_local_event_probability n p q hp

theorem recordFairSeed_each_local_d_event_probability (n : ℕ)
    (e : Fin (n + 1)) :
    (∫ r, if recordBitCode (recordDBits (recordSeedEquiv (n + 1) r) e) < 131
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) = (131 : ℝ) / 256 := by
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 e
  let ρ := recordSeedReindexEquiv (n + 1) σ
  let f : RecordSeed (n + 1) → ℝ := fun x =>
    if recordBitCode (recordDBits x 0) < 131 then 1 else 0
  have hcoord (x : RecordSeed (n + 1)) :
      recordBitCode (recordDBits (ρ x) 0) < 131 ↔
        recordBitCode (recordDBits x e) < 131 := by
    simp [ρ, recordSeedReindexEquiv, recordDBits, σ, Equiv.swap_apply_left]
  rw [recordFairSeed_integral_uniform_layout (n + 1)
    (fun x : RecordSeed (n + 1) =>
      if recordBitCode (recordDBits x e) < 131 then (1 : ℝ) else 0)]
  change (∑ x : RecordSeed (n + 1),
      if recordBitCode (recordDBits x e) < 131 then (1 : ℝ) else 0) /
      (Fintype.card (RecordSeed (n + 1)) : ℝ) = (131 : ℝ) / 256
  have hsum :
      (∑ x : RecordSeed (n + 1),
        if recordBitCode (recordDBits x e) < 131 then (1 : ℝ) else 0) =
      ∑ x : RecordSeed (n + 1), f (ρ x) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [f, hcoord x]
  rw [hsum, (ρ).sum_comp f]
  rw [← recordFairSeed_integral_uniform_layout (n + 1) f]
  have hfirst := recordFairSeed_first_local_d_event_probability n
  exact hfirst

theorem recordFairSeed_each_local_c_threshold_probability (n : ℕ) (e : Fin (n + 1)) :
    (∫ r, if recordBitCode (recordCBits (recordSeedEquiv (n + 1) r) e) < 31840
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) = (31840 : ℝ) / 262144 := by
  exact recordFairSeed_each_local_event_probability n e
    (fun r => recordBitCode (recordLocalCTranspose r).1 < 31840)
    ((31840 : ℝ) / 262144) record_local_c_threshold_probability

theorem recordFairSeed_each_local_t_threshold_probability (n : ℕ) (e : Fin (n + 1)) :
    (∫ r, if recordBitCode (recordTBits (recordSeedEquiv (n + 1) r) e) < 31840
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) = (31840 : ℝ) / 262144 := by
  exact recordFairSeed_each_local_event_probability n e
    (fun r => recordBitCode (recordLocalTTranspose r).1 < 31840)
    ((31840 : ℝ) / 262144) record_local_t_threshold_probability

theorem recordFairSeed_each_local_d_c_joint_probability (n : ℕ) (e : Fin (n + 1)) :
    (∫ r, if recordBitCode (recordDBits (recordSeedEquiv (n + 1) r) e) < 131 ∧
      recordBitCode (recordCBits (recordSeedEquiv (n + 1) r) e) < 31840
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) =
        ((131 : ℝ) / 256) * ((31840 : ℝ) / 262144) := by
  exact recordFairSeed_each_local_event_probability n e
    (fun r => recordBitCode (recordLocalDCTranspose r).1 < 131 ∧
      recordBitCode (recordLocalDCTranspose r).2.1 < 31840)
    (((131 : ℝ) / 256) * ((31840 : ℝ) / 262144)) record_local_d_c_joint_probability

theorem recordFairSeed_each_local_c_t_joint_probability (n : ℕ) (e : Fin (n + 1)) :
    (∫ r, if recordBitCode (recordCBits (recordSeedEquiv (n + 1) r) e) < 31840 ∧
      recordBitCode (recordTBits (recordSeedEquiv (n + 1) r) e) < 31840
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure (n + 1)) =
        ((31840 : ℝ) / 262144) * ((31840 : ℝ) / 262144) := by
  exact recordFairSeed_each_local_event_probability n e
    (fun r => recordBitCode (recordLocalCTTranspose r).1 < 31840 ∧
      recordBitCode (recordLocalCTTranspose r).2.1 < 31840)
    (((31840 : ℝ) / 262144) * ((31840 : ℝ) / 262144)) record_local_c_t_joint_probability

theorem recordFairSeed_all_local_c_t_joint_probability (n : ℕ) :
    (∫ r, if (∀ e, recordBitCode (recordCBits (recordSeedEquiv n r) e) < 31840 ∧
        recordBitCode (recordTBits (recordSeedEquiv n r) e) < 31840)
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
        (((31840 : ℝ) / 262144) * ((31840 : ℝ) / 262144)) ^ n := by
  exact recordFairSeed_all_local_predicate_probability n
    (fun x : RecordLocalSeed =>
      recordBitCode (recordLocalCTTranspose x).1 < 31840 ∧
      recordBitCode (recordLocalCTTranspose x).2.1 < 31840)
    (((31840 : ℝ) / 262144) * ((31840 : ℝ) / 262144))
    record_local_c_t_joint_probability

theorem recordFairSeed_all_local_d_c_joint_probability (n : ℕ) :
    (∫ r, if (∀ e, recordBitCode (recordDBits (recordSeedEquiv n r) e) < 131 ∧
      recordBitCode (recordCBits (recordSeedEquiv n r) e) < 31840)
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
        (((131 : ℝ) / 256) * ((31840 : ℝ) / 262144)) ^ n := by
  exact recordFairSeed_all_local_predicate_probability n
    (fun r => recordBitCode (recordLocalDCTranspose r).1 < 131 ∧
      recordBitCode (recordLocalDCTranspose r).2.1 < 31840)
    (((131 : ℝ) / 256) * ((31840 : ℝ) / 262144)) record_local_d_c_joint_probability

end TightCorner


