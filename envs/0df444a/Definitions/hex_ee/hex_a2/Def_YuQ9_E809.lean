-- Prove2me | Definitions.hex_ee.hex_a2.Def_YuQ9_E809
-- name    : YuQ9_E809
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T18:22:27.203272+00:00
-- url     : https://prove2.me/theorems/eea29305-d199-5b32-8f91-aa9633129240

import Mathlib
import Definitions.hex_1e.hex_7d.Def_YuQ9_E798
import Definitions.hex_29.hex_d5.Def_YuQ9_E805a
import Definitions.hex_12.hex_c0.Def_YuQ9_E797
import Definitions.hex_4e.hex_f1.Def_YuQ9_E710
import Definitions.hex_81.hex_e1.Def_YuQ9_E806
import Definitions.hex_e3.hex_0b.Def_YuQ9_E807
import Definitions.hex_22.hex_36.Def_YuQ9_E717
import Definitions.hex_38.hex_92.Def_YuQ9_E718
import Definitions.hex_6b.hex_fb.Def_YuQ9_E712
import Definitions.hex_5a.hex_59.Def_YuQ9_E713
import Definitions.hex_5d.hex_cc.Def_YuQ9_E715
import Definitions.hex_81.hex_6e.Def_YuQ9_E716
import Definitions.hex_a8.hex_33.Def_YuQ9_E714
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim4Scalar`: Soundness & Complete Claim 4 Scalar Bands (`[3/20, 1/4]` & `[42/100, 99/100]`)

Proves the complete soundness of the pure-kernel verifier `YuQ9.Exterior.Claim4ScalarEval`
for balanced Boolean functions `g : (Fin N → Bool) → ℝ` with `W₁(g) ≤ 2/5`:
1. Exact `QRat` arithmetic soundness (`evalQ`, `qNorm`, `qAdd`, `qSub`, `qMul`, `qSq`, `qCube`,
   `qMax`, `f9Q`, `qLe`, `qLt`, `qEq`, `qNonneg`, `qPos`, `qListLcm`, `qScaleToDen`).
2. The five scalar expectation bounds for balanced Boolean `g` with `W₁(g) ≤ 2/5` and `ρ ∈ [rLo, rHi]`:
   - `E[(T_ρ g)²] ≤ (2/5) rHi² + (3/5) rHi⁴`,
   - `E[(T_ρ g)² - rHi² |T_ρ g|] ≤ (2/5) · max_{r ∈ [rLo, rHi]} r² (1 - r)`,
   - `E[(T_ρ g)⁴] ≤ ((6/5) rHi² + (27/5) rHi⁴)²` (when `3 rHi² ≤ 1`),
   - `E[(T_ρ g)⁶] ≤ (2 rHi² + 15 rHi⁴)³` (when `5 rHi² ≤ 1`),
   - `E[(1/2) max((1 + |T_ρ g|)/2 - τ, 0)] ≤ U_cert` (when `1/2 ≤ τ` and `E[(T_ρ h - τ)_+] ≤ U_cert`
     for all `[0, 1]`-valued `h` with `E h ≤ 1/2`, discharged via `PolySOSCertKron` / `SqrtSOSCertKron`).
3. `checkClaim4Box_sound` and `checkClaim4Band_sound`: strict `expect (F9 ∘ noiseOp ρ g) < F9 ρ`
   across every certified contiguous rational band.
-/

namespace YuQ9.Exterior

open Set Finset
open YuQ9.Spec YuQ9.Bridge YuQ9.Ell YuQ9.Ell.PolySOSEval YuQ9.Ell.SqrtIdealSOSEval
open YuQ9.Exterior.Claim4ScalarEval

section Claim4Sound

/-! ## 1. Exact `QRat` Soundness -/

/-- Real value `num / den` of a `QRat`. -/
noncomputable def evalQ (q : QRat) : ℝ :=
  (q.num : ℝ) / (q.den : ℝ)

private lemma c_band_iff (a b : Bool) : band a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [band]

private lemma c_blt_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := by
  simp [Nat.blt_eq]

private lemma c_intNonneg_iff (a : Int) : intNonneg a = true ↔ 0 ≤ a := by
  cases a with
  | ofNat n => simp [intNonneg]
  | negSucc n => simp [intNonneg]

private lemma c_intPos_iff (a : Int) : intPos a = true ↔ 0 < a := by
  cases a with
  | ofNat n => cases n <;> simp [intPos]
  | negSucc n => simp [intPos]

private lemma c_intLe_iff (a b : Int) : intLe a b = true ↔ a ≤ b := by
  unfold intLe; rw [c_intNonneg_iff]; omega

private lemma c_intLt_iff (a b : Int) : intLt a b = true ↔ a < b := by
  unfold intLt; rw [c_intPos_iff]; omega

private lemma c_intEq_iff (a b : Int) : intEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intEq, Nat.beq_eq]

lemma qValid_iff (x : QRat) : qValid x = true ↔ 0 < x.den := by
  unfold qValid; exact c_blt_iff 0 x.den

lemma qValid_pos {x : QRat} (hx : qValid x = true) : (0 : ℝ) < (x.den : ℝ) := by
  exact_mod_cast (qValid_iff x).mp hx

lemma qNorm_valid {x : QRat} (hx : qValid x = true) : qValid (qNorm x) = true := by
  have hd : 0 < x.den := (qValid_iff x).mp hx
  unfold qNorm
  rw [if_pos ((c_blt_iff 0 x.den).mpr hd)]
  dsimp only
  split_ifs with hg
  · rw [qValid_iff]
    have hg1 : 1 < Nat.gcd x.num.natAbs x.den := (c_blt_iff _ _).mp hg
    have hdvd : Nat.gcd x.num.natAbs x.den ∣ x.den := Nat.gcd_dvd_right _ _
    have hle : Nat.gcd x.num.natAbs x.den ≤ x.den := Nat.le_of_dvd hd hdvd
    exact Nat.div_pos hle (by omega)
  · exact hx

lemma evalQ_qNorm {x : QRat} (hx : qValid x = true) : evalQ (qNorm x) = evalQ x := by
  have hd : 0 < x.den := (qValid_iff x).mp hx
  unfold qNorm
  rw [if_pos ((c_blt_iff 0 x.den).mpr hd)]
  dsimp only
  split_ifs with hg
  · set g := Nat.gcd x.num.natAbs x.den
    have hg0 : 0 < g := by have := (c_blt_iff 1 g).mp hg; omega
    have hdg_den : g ∣ x.den := Nat.gcd_dvd_right _ _
    have hdg_num_nat : g ∣ x.num.natAbs := Nat.gcd_dvd_left _ _
    have hdg_num : (Int.ofNat g) ∣ x.num := Int.ofNat_dvd_left.mpr hdg_num_nat
    have hmul_den : (x.den / g) * g = x.den := Nat.div_mul_cancel hdg_den
    have hmul_num : (x.num / Int.ofNat g) * Int.ofNat g = x.num := Int.ediv_mul_cancel hdg_num
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hdenR : (x.den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hqdenR : ((x.den / g : Nat) : ℝ) ≠ 0 := by
      have : 0 < x.den / g := Nat.div_pos (Nat.le_of_dvd hd hdg_den) hg0
      exact_mod_cast this.ne'
    unfold evalQ
    dsimp only
    rw [div_eq_div_iff hqdenR hdenR]
    have hnR : ((x.num / Int.ofNat g : Int) : ℝ) * (g : ℝ) = (x.num : ℝ) := by
      have := congrArg (fun z : Int => (z : ℝ)) hmul_num
      simpa using this
    have hdR : ((x.den / g : Nat) : ℝ) * (g : ℝ) = (x.den : ℝ) := by
      have := congrArg (fun n : Nat => (n : ℝ)) hmul_den
      simpa using this
    apply mul_right_cancel₀ hgR
    calc ((x.num / Int.ofNat g : Int) : ℝ) * (x.den : ℝ) * (g : ℝ)
        = (((x.num / Int.ofNat g : Int) : ℝ) * (g : ℝ)) * (x.den : ℝ) := by ring
      _ = (x.num : ℝ) * (x.den : ℝ) := by rw [hnR]
      _ = (x.num : ℝ) * (((x.den / g : Nat) : ℝ) * (g : ℝ)) := by rw [hdR]
      _ = (x.num : ℝ) * ((x.den / g : Nat) : ℝ) * (g : ℝ) := by ring
  · rfl

lemma qAdd_valid {a b : QRat} (ha : qValid a = true) (hb : qValid b = true) :
    qValid (qAdd a b) = true := by
  apply qNorm_valid
  rw [qValid_iff]
  exact Nat.mul_pos ((qValid_iff a).mp ha) ((qValid_iff b).mp hb)

lemma evalQ_qAdd {a b : QRat} (ha : qValid a = true) (hb : qValid b = true) :
    evalQ (qAdd a b) = evalQ a + evalQ b := by
  have hab : qValid ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den⟩ = true := by
    rw [qValid_iff]; exact Nat.mul_pos ((qValid_iff a).mp ha) ((qValid_iff b).mp hb)
  unfold qAdd
  rw [evalQ_qNorm hab]
  unfold evalQ; dsimp only
  have ha' : (a.den : ℝ) ≠ 0 := (qValid_pos ha).ne'
  have hb' : (b.den : ℝ) ≠ 0 := (qValid_pos hb).ne'
  simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [ha', hb']

lemma qSub_valid {a b : QRat} (ha : qValid a = true) (hb : qValid b = true) :
    qValid (qSub a b) = true := by
  apply qNorm_valid
  rw [qValid_iff]
  exact Nat.mul_pos ((qValid_iff a).mp ha) ((qValid_iff b).mp hb)

lemma evalQ_qSub {a b : QRat} (ha : qValid a = true) (hb : qValid b = true) :
    evalQ (qSub a b) = evalQ a - evalQ b := by
  have hab : qValid ⟨a.num * Int.ofNat b.den - b.num * Int.ofNat a.den, a.den * b.den⟩ = true := by
    rw [qValid_iff]; exact Nat.mul_pos ((qValid_iff a).mp ha) ((qValid_iff b).mp hb)
  unfold qSub
  rw [evalQ_qNorm hab]
  unfold evalQ; dsimp only
  have ha' : (a.den : ℝ) ≠ 0 := (qValid_pos ha).ne'
  have hb' : (b.den : ℝ) ≠ 0 := (qValid_pos hb).ne'
  simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [ha', hb']

lemma qMul_valid {a b : QRat} (ha : qValid a = true) (hb : qValid b = true) :
    qValid (qMul a b) = true := by
  apply qNorm_valid
  rw [qValid_iff]
  exact Nat.mul_pos ((qValid_iff a).mp ha) ((qValid_iff b).mp hb)

lemma evalQ_qMul {a b : QRat} (ha : qValid a = true) (hb : qValid b = true) :
    evalQ (qMul a b) = evalQ a * evalQ b := by
  have hab : qValid ⟨a.num * b.num, a.den * b.den⟩ = true := by
    rw [qValid_iff]; exact Nat.mul_pos ((qValid_iff a).mp ha) ((qValid_iff b).mp hb)
  unfold qMul
  rw [evalQ_qNorm hab]
  unfold evalQ; dsimp only
  push_cast; ring

lemma qSq_valid {a : QRat} (ha : qValid a = true) : qValid (qSq a) = true :=
  qMul_valid ha ha

lemma evalQ_qSq {a : QRat} (ha : qValid a = true) : evalQ (qSq a) = evalQ a ^ 2 := by
  unfold qSq; rw [evalQ_qMul ha ha, sq]

lemma qCube_valid {a : QRat} (ha : qValid a = true) : qValid (qCube a) = true :=
  qMul_valid (qSq_valid ha) ha

lemma evalQ_qCube {a : QRat} (ha : qValid a = true) : evalQ (qCube a) = evalQ a ^ 3 := by
  unfold qCube; rw [evalQ_qMul (qSq_valid ha) ha, evalQ_qSq ha]; ring

lemma qLe_sound {a b : QRat} (h : qLe a b = true) :
    qValid a = true ∧ qValid b = true ∧ evalQ a ≤ evalQ b := by
  unfold qLe at h
  obtain ⟨ha, h2⟩ := (c_band_iff _ _).mp h
  obtain ⟨hb, hle⟩ := (c_band_iff _ _).mp h2
  refine ⟨ha, hb, ?_⟩
  have hleI : a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den := (c_intLe_iff _ _).mp hle
  have hleR : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast hleI
  unfold evalQ
  exact (div_le_div_iff₀ (qValid_pos ha) (qValid_pos hb)).mpr hleR

lemma qLe_of_le {a b : QRat} (ha : qValid a = true) (hb : qValid b = true)
    (hle : evalQ a ≤ evalQ b) : qLe a b = true := by
  unfold qLe
  rw [c_band_iff, c_band_iff, c_intLe_iff]
  refine ⟨ha, hb, ?_⟩
  have hR : (a.num : ℝ) * (b.den : ℝ) ≤ (b.num : ℝ) * (a.den : ℝ) :=
    (div_le_div_iff₀ (qValid_pos ha) (qValid_pos hb)).mp hle
  exact_mod_cast hR

lemma qLt_sound {a b : QRat} (h : qLt a b = true) :
    qValid a = true ∧ qValid b = true ∧ evalQ a < evalQ b := by
  unfold qLt at h
  obtain ⟨ha, h2⟩ := (c_band_iff _ _).mp h
  obtain ⟨hb, hlt⟩ := (c_band_iff _ _).mp h2
  refine ⟨ha, hb, ?_⟩
  have hltI : a.num * Int.ofNat b.den < b.num * Int.ofNat a.den := (c_intLt_iff _ _).mp hlt
  have hltR : (a.num : ℝ) * (b.den : ℝ) < (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast hltI
  unfold evalQ
  exact (div_lt_div_iff₀ (qValid_pos ha) (qValid_pos hb)).mpr hltR

lemma qEq_sound {a b : QRat} (h : qEq a b = true) :
    qValid a = true ∧ qValid b = true ∧ evalQ a = evalQ b := by
  unfold qEq at h
  obtain ⟨ha, h2⟩ := (c_band_iff _ _).mp h
  obtain ⟨hb, heq⟩ := (c_band_iff _ _).mp h2
  refine ⟨ha, hb, ?_⟩
  have heqI : a.num * Int.ofNat b.den = b.num * Int.ofNat a.den := (c_intEq_iff _ _).mp heq
  have heqR : (a.num : ℝ) * (b.den : ℝ) = (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast heqI
  unfold evalQ
  exact (div_eq_div_iff (qValid_pos ha).ne' (qValid_pos hb).ne').mpr heqR

lemma qNonneg_sound {a : QRat} (h : qNonneg a = true) :
    qValid a = true ∧ 0 ≤ evalQ a := by
  unfold qNonneg at h
  obtain ⟨ha, hn⟩ := (c_band_iff _ _).mp h
  refine ⟨ha, ?_⟩
  have h0 : (0 : ℝ) ≤ (a.num : ℝ) := by exact_mod_cast (c_intNonneg_iff _).mp hn
  exact div_nonneg h0 (qValid_pos ha).le

lemma qPos_sound {a : QRat} (h : qPos a = true) :
    qValid a = true ∧ 0 < evalQ a := by
  unfold qPos at h
  obtain ⟨ha, hp⟩ := (c_band_iff _ _).mp h
  refine ⟨ha, ?_⟩
  have h0 : (0 : ℝ) < (a.num : ℝ) := by exact_mod_cast (c_intPos_iff _).mp hp
  exact div_pos h0 (qValid_pos ha)

lemma qMax_valid {a b : QRat} (ha : qValid a = true) (hb : qValid b = true) :
    qValid (qMax a b) = true := by
  unfold qMax; split_ifs <;> assumption

lemma evalQ_qMax {a b : QRat} (ha : qValid a = true) (hb : qValid b = true) :
    evalQ (qMax a b) = max (evalQ a) (evalQ b) := by
  unfold qMax
  by_cases h : qLe a b = true
  · rw [if_pos h]
    exact (max_eq_right (qLe_sound h).2.2).symm
  · rw [if_neg h]
    have hgt : evalQ b < evalQ a := by
      by_contra hle; push Not at hle
      exact h (qLe_of_le ha hb hle)
    exact (max_eq_left hgt.le).symm

lemma f9Q_valid {t : QRat} (ht : qValid t = true) : qValid (f9Q t) = true := by
  unfold f9Q
  have ht2 := qSq_valid ht
  have hv1 : qValid ⟨84, 1⟩ = true := by decide
  have hv2 : qValid ⟨9, 1⟩ = true := by decide
  have hv3 : qValid ⟨126, 1⟩ = true := by decide
  have hv4 : qValid ⟨36, 1⟩ = true := by decide
  exact qMul_valid ht2 (qAdd_valid hv4 (qMul_valid ht2 (qAdd_valid hv3 (qMul_valid ht2 (qAdd_valid hv1 (qMul_valid hv2 ht2))))))

lemma evalQ_f9Q {t : QRat} (ht : qValid t = true) : evalQ (f9Q t) = F9 (evalQ t) := by
  unfold f9Q F9
  have ht2 := qSq_valid ht
  have hv1 : qValid ⟨84, 1⟩ = true := by decide
  have hv2 : qValid ⟨9, 1⟩ = true := by decide
  have hv3 : qValid ⟨126, 1⟩ = true := by decide
  have hv4 : qValid ⟨36, 1⟩ = true := by decide
  have h1 := qMul_valid hv2 ht2
  have h2 := qAdd_valid hv1 h1
  have h3 := qMul_valid ht2 h2
  have h4 := qAdd_valid hv3 h3
  have h5 := qMul_valid ht2 h4
  have h6 := qAdd_valid hv4 h5
  dsimp only
  rw [evalQ_qMul ht2 h6, evalQ_qAdd hv4 h5, evalQ_qMul ht2 h4, evalQ_qAdd hv3 h3,
      evalQ_qMul ht2 h2, evalQ_qAdd hv1 h1, evalQ_qMul hv2 ht2, evalQ_qSq ht]
  simp only [evalQ]; norm_num; ring

lemma qListLcm_pos_and_dvd (acc : Nat) (hacc : 0 < acc) (qs : List QRat)
    (hqs : ∀ q ∈ qs, qValid q = true) :
    0 < qListLcm acc qs ∧ acc ∣ qListLcm acc qs ∧ ∀ q ∈ qs, q.den ∣ qListLcm acc qs := by
  induction qs generalizing acc with
  | nil => exact ⟨hacc, dvd_refl _, fun _ h => nomatch h⟩
  | cons q rest ih =>
    have hq : 0 < q.den := (qValid_iff q).mp (hqs q (List.mem_cons_self ..))
    have hl_pos : 0 < Nat.lcm acc q.den := Nat.lcm_pos hacc hq
    obtain ⟨hpos, hdvd_l, hdvd_r⟩ := ih (Nat.lcm acc q.den) hl_pos
      (fun r hr => hqs r (List.mem_cons_of_mem _ hr))
    refine ⟨hpos, dvd_trans (Nat.dvd_lcm_left acc q.den) hdvd_l, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact dvd_trans (Nat.dvd_lcm_right acc r.den) hdvd_l
    · exact hdvd_r r hr'

lemma evalQ_scaleToDen {D : Nat} {q : QRat} (hq : qValid q = true) (hdvd : q.den ∣ D) :
    ((qScaleToDen D q : Int) : ℝ) = (D : ℝ) * evalQ q := by
  unfold qScaleToDen evalQ
  rw [withInt_eq]
  have hqpos : (0 : ℝ) < (q.den : ℝ) := qValid_pos hq
  have hmul : (D / q.den) * q.den = D := Nat.div_mul_cancel hdvd
  have hmulR : ((D / q.den : Nat) : ℝ) * (q.den : ℝ) = (D : ℝ) := by exact_mod_cast hmul
  dsimp only [id]
  simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast]
  have hqne : (q.den : ℝ) ≠ 0 := hqpos.ne'
  field_simp [hqne]
  rw [← hmulR]; ring

/-! ## 2. The Five Scalar Expectation Bounds (`W₁(g) ≤ 2/5`) -/

/-- Unified `L²` noise bound: for any balanced Boolean `g` with `W₁(g) ≤ 2/5` and any `σ : ℝ`
with `σ² ≤ 1`, `E[(T_σ g)²] ≤ (2/5) σ² + (3/5) σ⁴`. -/
theorem expect_T_sq_le_of_W1 {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced g) (hB : IsBoolean g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {σ : ℝ} (hσ : σ ^ 2 ≤ 1) :
    QStab.E (fun x => QStab.T σ g x ^ 2) ≤ (2 / 5) * σ ^ 2 + (3 / 5) * σ ^ 4 := by
  have hparseval_T : QStab.E (fun x => QStab.T σ g x ^ 2) =
      ∑ S : Finset (Fin N), (σ ^ 2) ^ S.card * QStab.fc g S ^ 2 := by
    have hsq : (fun x => QStab.T σ g x ^ 2) = fun x => QStab.T σ g x * QStab.T σ g x := by
      funext x; ring
    rw [hsq, QStab.plancherel]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [QStab.fc_T]; ring
  have hparseval_g : ∑ S : Finset (Fin N), QStab.fc g S ^ 2 = 1 :=
    QStab.sum_fc_sq_of_isBoolean hB
  have hfc0 : QStab.fc g ∅ = 0 := by
    rw [QStab.fc_empty, ← isBalanced_iff_qstab]; exact hbal
  set singletons : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
  have hW1_eq : QStab.W1 g = ∑ S ∈ singletons, QStab.fc g S ^ 2 := by
    unfold QStab.W1; symm
    exact Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)
  have hσ2_nn : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hsplit : ∑ S : Finset (Fin N), (σ ^ 2) ^ S.card * QStab.fc g S ^ 2 =
      ∑ S ∈ singletons, (σ ^ 2) ^ S.card * QStab.fc g S ^ 2 +
      ∑ S ∈ Finset.univ \ singletons, (σ ^ 2) ^ S.card * QStab.fc g S ^ 2 := by
    have hsp := Finset.sum_sdiff (s₁ := singletons) (s₂ := Finset.univ)
      (f := fun S => (σ ^ 2) ^ S.card * QStab.fc g S ^ 2) (Finset.subset_univ _)
    linarith
  have h1 : ∑ S ∈ singletons, (σ ^ 2) ^ S.card * QStab.fc g S ^ 2 = σ ^ 2 * QStab.W1 g := by
    rw [hW1_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
    simp
  have h2 : ∑ S ∈ Finset.univ \ singletons, (σ ^ 2) ^ S.card * QStab.fc g S ^ 2 ≤
      σ ^ 4 * ∑ S ∈ Finset.univ \ singletons, QStab.fc g S ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hnot : S ∉ singletons := (Finset.mem_sdiff.mp hS).2
    rcases Nat.lt_or_ge S.card 2 with hlt | hge
    · interval_cases hc : S.card
      · rw [Finset.card_eq_zero.mp hc, hfc0]; norm_num
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
        exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hnot
    · have hpow : (σ ^ 2) ^ S.card ≤ (σ ^ 2) ^ 2 := pow_le_pow_of_le_one hσ2_nn hσ hge
      have hpow' : (σ ^ 2) ^ S.card ≤ σ ^ 4 := by
        have hsq4 : (σ ^ 2) ^ 2 = σ ^ 4 := by ring
        linarith
      exact mul_le_mul_of_nonneg_right hpow' (sq_nonneg _)
  have hrest : ∑ S ∈ Finset.univ \ singletons, QStab.fc g S ^ 2 = 1 - QStab.W1 g := by
    have hsp := Finset.sum_sdiff (s₁ := singletons) (s₂ := Finset.univ)
      (f := fun S => QStab.fc g S ^ 2) (Finset.subset_univ _)
    rw [← hW1_eq, hparseval_g] at hsp
    linarith
  have hdiff_nn : 0 ≤ σ ^ 2 - σ ^ 4 := by nlinarith
  rw [hparseval_T, hsplit, h1]
  nlinarith

/-- Bound 1 (`U²`): `E[(T_ρ g)²] ≤ (2/5) rHi² + (3/5) rHi⁴` for `0 ≤ ρ ≤ rHi ≤ 1`. -/
theorem expect_u2_le {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced g) (hB : IsBoolean g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ rHi : ℝ} (hρ0 : 0 ≤ ρ) (hρhi : ρ ≤ rHi) (hrHi1 : rHi ≤ 1) :
    QStab.E (fun x => QStab.T ρ g x ^ 2) ≤ (2 / 5) * rHi ^ 2 + (3 / 5) * rHi ^ 4 := by
  have h1 := expect_T_sq_le_of_W1 hbal hB hW1 (σ := ρ) (by nlinarith)
  have hsq : ρ ^ 2 ≤ rHi ^ 2 := by nlinarith
  have h4 : ρ ^ 4 ≤ rHi ^ 4 := by nlinarith [sq_nonneg ρ, sq_nonneg rHi]
  linarith

/-- Bound 2 (`U⁴`): when `3 rHi² ≤ 1`, `E[(T_ρ g)⁴] ≤ ((6/5) rHi² + (27/5) rHi⁴)²`. -/
theorem expect_u4_le {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced g) (hB : IsBoolean g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ rHi : ℝ} (hρ0 : 0 ≤ ρ) (hρhi : ρ ≤ rHi) (h3 : 3 * rHi ^ 2 ≤ 1) :
    QStab.E (fun x => QStab.T ρ g x ^ 4) ≤ ((6 / 5) * rHi ^ 2 + (27 / 5) * rHi ^ 4) ^ 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ2 : (Real.sqrt 3 * ρ) ^ 2 = 3 * ρ ^ 2 := by rw [mul_pow, hs3]
  have hρ2 : ρ ^ 2 ≤ rHi ^ 2 := by nlinarith
  have hσle1 : (Real.sqrt 3 * ρ) ^ 2 ≤ 1 := by rw [hσ2]; linarith
  have hhc := YuQ9.HC.hypercontractive_four_T ρ g
  have h2 := expect_T_sq_le_of_W1 hbal hB hW1 hσle1
  have h4 : (Real.sqrt 3 * ρ) ^ 4 = 9 * ρ ^ 4 := by
    calc (Real.sqrt 3 * ρ) ^ 4 = ((Real.sqrt 3 * ρ) ^ 2) ^ 2 := by ring
      _ = (3 * ρ ^ 2) ^ 2 := by rw [hσ2]
      _ = 9 * ρ ^ 4 := by ring
  rw [hσ2, h4] at h2
  have hbase : QStab.E (fun x => QStab.T (Real.sqrt 3 * ρ) g x ^ 2) ≤
      (6 / 5) * rHi ^ 2 + (27 / 5) * rHi ^ 4 := by
    have hρ4 : ρ ^ 4 ≤ rHi ^ 4 := by nlinarith [sq_nonneg ρ, sq_nonneg rHi]
    linarith
  have hnn : 0 ≤ QStab.E (fun x => QStab.T (Real.sqrt 3 * ρ) g x ^ 2) :=
    QStab.HC.E_nonneg_of fun x => sq_nonneg _
  exact hhc.trans (pow_le_pow_left₀ hnn hbase 2)

/-- Bound 3 (`U⁶`): when `5 rHi² ≤ 1`, `E[(T_ρ g)⁶] ≤ (2 rHi² + 15 rHi⁴)³`. -/
theorem expect_u6_le {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced g) (hB : IsBoolean g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ rHi : ℝ} (hρ0 : 0 ≤ ρ) (hρhi : ρ ≤ rHi) (h5 : 5 * rHi ^ 2 ≤ 1) :
    QStab.E (fun x => QStab.T ρ g x ^ 6) ≤ (2 * rHi ^ 2 + 15 * rHi ^ 4) ^ 3 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hσ2 : (Real.sqrt 5 * ρ) ^ 2 = 5 * ρ ^ 2 := by rw [mul_pow, hs5]
  have hρ2 : ρ ^ 2 ≤ rHi ^ 2 := by nlinarith
  have hσle1 : (Real.sqrt 5 * ρ) ^ 2 ≤ 1 := by rw [hσ2]; linarith
  have hhc := YuQ9.HC.hypercontractive_six_T ρ g
  have h2 := expect_T_sq_le_of_W1 hbal hB hW1 hσle1
  have h4 : (Real.sqrt 5 * ρ) ^ 4 = 25 * ρ ^ 4 := by
    calc (Real.sqrt 5 * ρ) ^ 4 = ((Real.sqrt 5 * ρ) ^ 2) ^ 2 := by ring
      _ = (5 * ρ ^ 2) ^ 2 := by rw [hσ2]
      _ = 25 * ρ ^ 4 := by ring
  rw [hσ2, h4] at h2
  have hbase : QStab.E (fun x => QStab.T (Real.sqrt 5 * ρ) g x ^ 2) ≤
      2 * rHi ^ 2 + 15 * rHi ^ 4 := by
    have hρ4 : ρ ^ 4 ≤ rHi ^ 4 := by nlinarith [sq_nonneg ρ, sq_nonneg rHi]
    linarith
  have hnn : 0 ≤ QStab.E (fun x => QStab.T (Real.sqrt 5 * ρ) g x ^ 2) :=
    QStab.HC.E_nonneg_of fun x => sq_nonneg _
  exact hhc.trans (pow_le_pow_left₀ hnn hbase 3)

/-- Exact 1D cubic bound on `r² (1 - r)` over `[rLo, rHi] ⊆ [0, 1]`. -/
theorem r2_one_sub_r_le_r2OneSubRMax {rLo rHi : QRat}
    (hrLo : qValid rLo = true) (hrHi : qValid rHi = true)
    (h0 : 0 ≤ evalQ rLo) (_h1 : evalQ rHi ≤ 1)
    {ρ : ℝ} (hlo : evalQ rLo ≤ ρ) (hhi : ρ ≤ evalQ rHi) :
    ρ ^ 2 * (1 - ρ) ≤ evalQ (r2OneSubRMax rLo rHi) := by
  have h1q : qValid qOne = true := by decide
  have h23 : qValid ⟨2, 3⟩ = true := by decide
  have h427 : qValid ⟨4, 27⟩ = true := by decide
  have hvLo_v : qValid (qMul (qSq rLo) (qSub qOne rLo)) = true :=
    qMul_valid (qSq_valid hrLo) (qSub_valid h1q hrLo)
  have hvHi_v : qValid (qMul (qSq rHi) (qSub qOne rHi)) = true :=
    qMul_valid (qSq_valid hrHi) (qSub_valid h1q hrHi)
  have hm0_v : qValid (qMax (qMul (qSq rLo) (qSub qOne rLo)) (qMul (qSq rHi) (qSub qOne rHi))) = true :=
    qMax_valid hvLo_v hvHi_v
  have hevLo : evalQ (qMul (qSq rLo) (qSub qOne rLo)) = evalQ rLo ^ 2 * (1 - evalQ rLo) := by
    rw [evalQ_qMul (qSq_valid hrLo) (qSub_valid h1q hrLo), evalQ_qSq hrLo, evalQ_qSub h1q hrLo]
    simp [evalQ, qOne]
  have hevHi : evalQ (qMul (qSq rHi) (qSub qOne rHi)) = evalQ rHi ^ 2 * (1 - evalQ rHi) := by
    rw [evalQ_qMul (qSq_valid hrHi) (qSub_valid h1q hrHi), evalQ_qSq hrHi, evalQ_qSub h1q hrHi]
    simp [evalQ, qOne]
  have hev23 : evalQ ⟨2, 3⟩ = (2 : ℝ) / 3 := by simp [evalQ]
  have hev427 : evalQ ⟨4, 27⟩ = (4 : ℝ) / 27 := by simp [evalQ]
  unfold r2OneSubRMax
  dsimp only
  split_ifs with hmid
  · rw [evalQ_qMax hm0_v h427, hev427]
    refine le_trans ?_ (le_max_right _ _)
    have hρ0 : 0 ≤ ρ := le_trans h0 hlo
    nlinarith [sq_nonneg (ρ - 2 / 3), mul_nonneg (sq_nonneg (ρ - 2 / 3)) (show (0 : ℝ) ≤ ρ + 1 / 3 by linarith)]
  · rw [evalQ_qMax hvLo_v hvHi_v, hevLo, hevHi]
    -- Either `evalQ rHi < 2/3` or `2/3 < evalQ rLo`
    have hor : evalQ rHi ≤ 2 / 3 ∨ 2 / 3 ≤ evalQ rLo := by
      by_contra hnot; push Not at hnot
      have ha : qLe rLo ⟨2, 3⟩ = true := qLe_of_le hrLo h23 (by rw [hev23]; exact hnot.2.le)
      have hb : qLe ⟨2, 3⟩ rHi = true := qLe_of_le h23 hrHi (by rw [hev23]; exact hnot.1.le)
      exact hmid ((c_band_iff _ _).mpr ⟨ha, hb⟩)
    rcases hor with hhi23 | hlo23
    · refine le_trans ?_ (le_max_right _ _)
      have hρ0 : 0 ≤ ρ := le_trans h0 hlo
      have hrh0 : 0 ≤ evalQ rHi := le_trans hρ0 hhi
      have hfac : 0 ≤ evalQ rHi + ρ - (evalQ rHi ^ 2 + evalQ rHi * ρ + ρ ^ 2) := by
        have h1' : 0 ≤ (2 / 3 - evalQ rHi) * evalQ rHi := mul_nonneg (by linarith) hrh0
        have h2' : 0 ≤ (2 / 3 - ρ) * ρ := mul_nonneg (by linarith) hρ0
        have h3' : 0 ≤ (2 / 3 - evalQ rHi) * ρ := mul_nonneg (by linarith) hρ0
        have h4' : 0 ≤ (2 / 3 - ρ) * evalQ rHi := mul_nonneg (by linarith) hrh0
        linarith
      nlinarith [mul_nonneg (show 0 ≤ evalQ rHi - ρ by linarith) hfac]
    · refine le_trans ?_ (le_max_left _ _)
      have hρ0 : 0 ≤ ρ := le_trans h0 hlo
      have hfac : 0 ≤ ρ ^ 2 + ρ * evalQ rLo + evalQ rLo ^ 2 - ρ - evalQ rLo := by
        have h1' : 0 ≤ (ρ - 2 / 3) * ρ := mul_nonneg (by linarith) hρ0
        have h2' : 0 ≤ (evalQ rLo - 2 / 3) * evalQ rLo := mul_nonneg (by linarith) h0
        have h3' : 0 ≤ (ρ - 2 / 3) * evalQ rLo := mul_nonneg (by linarith) h0
        have h4' : 0 ≤ (evalQ rLo - 2 / 3) * ρ := mul_nonneg (by linarith) hρ0
        linarith
      nlinarith [mul_nonneg (show 0 ≤ ρ - evalQ rLo by linarith) hfac]

/-- Bound 4 (`U² - rHi² |U|`):
`E[(T_ρ g)² - rHi² |T_ρ g|] ≤ (2/5) · ρ² (1 - ρ)` for balanced Boolean `g` with `W₁(g) ≤ 2/5`
and `0 ≤ ρ ≤ rHi ≤ 1`. -/
theorem expect_diff_le {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced g) (hB : IsBoolean g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ rHi : ℝ} (hρ0 : 0 ≤ ρ) (hρhi : ρ ≤ rHi) (hrHi1 : rHi ≤ 1) :
    QStab.E (fun x => QStab.T ρ g x ^ 2 - rHi ^ 2 * |QStab.T ρ g x|) ≤
      (2 / 5) * (ρ ^ 2 * (1 - ρ)) := by
  have hpt : ∀ x, QStab.T ρ g x ^ 2 - rHi ^ 2 * |QStab.T ρ g x| ≤
      QStab.T ρ g x ^ 2 - rHi ^ 2 * (g x * QStab.T ρ g x) := by
    intro x
    have hgx : |g x| = 1 := by rcases hB x with h | h <;> rw [h] <;> norm_num
    have hle : g x * QStab.T ρ g x ≤ |QStab.T ρ g x| := by
      calc g x * QStab.T ρ g x ≤ |g x * QStab.T ρ g x| := le_abs_self _
        _ = |g x| * |QStab.T ρ g x| := abs_mul _ _
        _ = |QStab.T ρ g x| := by rw [hgx, one_mul]
    nlinarith [sq_nonneg rHi]
  have h1 : QStab.E (fun x => QStab.T ρ g x ^ 2 - rHi ^ 2 * |QStab.T ρ g x|) ≤
      QStab.E (fun x => QStab.T ρ g x ^ 2) - rHi ^ 2 * QStab.E (fun x => g x * QStab.T ρ g x) := by
    have hsub : (fun x => QStab.T ρ g x ^ 2 - rHi ^ 2 * (g x * QStab.T ρ g x)) =
        fun x => QStab.T ρ g x ^ 2 + (-rHi ^ 2) * (g x * QStab.T ρ g x) := by funext x; ring
    calc QStab.E (fun x => QStab.T ρ g x ^ 2 - rHi ^ 2 * |QStab.T ρ g x|)
        ≤ QStab.E (fun x => QStab.T ρ g x ^ 2 - rHi ^ 2 * (g x * QStab.T ρ g x)) := QStab.E_mono hpt
      _ = QStab.E (fun x => QStab.T ρ g x ^ 2) + (-rHi ^ 2) * QStab.E (fun x => g x * QStab.T ρ g x) := by
          rw [hsub, QStab.E_add, QStab.E_smul]
      _ = _ := by ring
  have hparseval : QStab.E (fun x => QStab.T ρ g x ^ 2) - rHi ^ 2 * QStab.E (fun x => g x * QStab.T ρ g x) =
      ∑ S : Finset (Fin N), (ρ ^ (2 * S.card) - rHi ^ 2 * ρ ^ S.card) * QStab.fc g S ^ 2 := by
    have hsq : (fun x => QStab.T ρ g x ^ 2) = fun x => QStab.T ρ g x * QStab.T ρ g x := by funext x; ring
    rw [hsq, QStab.plancherel, QStab.plancherel, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [QStab.fc_T, pow_mul]; ring
  have hfc0 : QStab.fc g ∅ = 0 := by
    rw [QStab.fc_empty, ← isBalanced_iff_qstab]; exact hbal
  set singletons : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).image (fun i => ({i} : Finset (Fin N)))
  have hW1_eq : QStab.W1 g = ∑ S ∈ singletons, QStab.fc g S ^ 2 := by
    unfold QStab.W1; symm
    exact Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)
  have hterm_le : ∀ S : Finset (Fin N),
      (ρ ^ (2 * S.card) - rHi ^ 2 * ρ ^ S.card) * QStab.fc g S ^ 2 ≤
      if S ∈ singletons then (ρ ^ 2 * (1 - ρ)) * QStab.fc g S ^ 2 else 0 := by
    intro S
    by_cases hS : S ∈ singletons
    · rw [if_pos hS]
      rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
      simp only [Finset.card_singleton, mul_one, pow_one]
      have hcoef : ρ ^ 2 - rHi ^ 2 * ρ ≤ ρ ^ 2 * (1 - ρ) := by
        have hsq : ρ ^ 2 ≤ rHi ^ 2 := by nlinarith
        nlinarith
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    · rw [if_neg hS]
      rcases Nat.lt_or_ge S.card 2 with hlt | hge
      · interval_cases hc : S.card
        · rw [Finset.card_eq_zero.mp hc, hfc0]; norm_num
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
          exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hS
      · have hρ1 : ρ ≤ 1 := le_trans hρhi hrHi1
        have hpow : ρ ^ S.card ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 hge
        have hpow_le : ρ ^ S.card ≤ rHi ^ 2 := le_trans hpow (by nlinarith)
        have hfac : ρ ^ (2 * S.card) - rHi ^ 2 * ρ ^ S.card ≤ 0 := by
          have : ρ ^ (2 * S.card) - rHi ^ 2 * ρ ^ S.card = ρ ^ S.card * (ρ ^ S.card - rHi ^ 2) := by
            rw [two_mul, pow_add]; ring
          rw [this]
          exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hρ0 _) (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg hfac (sq_nonneg _)
  have hsum : ∑ S : Finset (Fin N), (ρ ^ (2 * S.card) - rHi ^ 2 * ρ ^ S.card) * QStab.fc g S ^ 2 ≤
      (ρ ^ 2 * (1 - ρ)) * QStab.W1 g := by
    calc ∑ S : Finset (Fin N), (ρ ^ (2 * S.card) - rHi ^ 2 * ρ ^ S.card) * QStab.fc g S ^ 2
        ≤ ∑ S : Finset (Fin N), if S ∈ singletons then (ρ ^ 2 * (1 - ρ)) * QStab.fc g S ^ 2 else 0 :=
          Finset.sum_le_sum fun S _ => hterm_le S
      _ = ∑ S ∈ singletons, (ρ ^ 2 * (1 - ρ)) * QStab.fc g S ^ 2 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = (ρ ^ 2 * (1 - ρ)) * QStab.W1 g := by rw [← Finset.mul_sum, ← hW1_eq]
  have hρ_nn : 0 ≤ ρ ^ 2 * (1 - ρ) := mul_nonneg (sq_nonneg ρ) (by linarith [le_trans hρhi hrHi1])
  calc QStab.E (fun x => QStab.T ρ g x ^ 2 - rHi ^ 2 * |QStab.T ρ g x|)
      ≤ (ρ ^ 2 * (1 - ρ)) * QStab.W1 g := le_trans h1 (by rw [hparseval]; exact hsum)
    _ ≤ (ρ ^ 2 * (1 - ρ)) * (2 / 5) := mul_le_mul_of_nonneg_left hW1 hρ_nn
    _ = (2 / 5) * (ρ ^ 2 * (1 - ρ)) := by ring

/-- Bound 5 (Lorenz hinge): for balanced Boolean `g`, `1/2 ≤ τ`, and any upper bound `U` valid
for all `[0, 1]`-valued functions `h` with `E h ≤ 1/2`, we have
`E[(1/2) max((1 + |T_ρ g|)/2 - τ, 0)] ≤ U`. -/
theorem expect_lorenz_hinge_le {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced g) (hB : IsBoolean g) {ρ τ U : ℝ} (hτ : 1 / 2 ≤ τ)
    (hU : ∀ h : (Fin N → Bool) → ℝ, (∀ x, h x ∈ Icc (0 : ℝ) 1) → QStab.E h ≤ 1 / 2 →
      QStab.E (fun x => max (QStab.T ρ h x - τ) 0) ≤ U) :
    QStab.E (fun x => (1 / 2) * max ((1 + |QStab.T ρ g x|) / 2 - τ) 0) ≤ U := by
  let hp : (Fin N → Bool) → ℝ := fun x => (1 + g x) / 2
  let hm : (Fin N → Bool) → ℝ := fun x => (1 - g x) / 2
  have hEg : QStab.E g = 0 := (isBalanced_iff_qstab g).mp hbal
  have hhp_mem : ∀ x, hp x ∈ Icc (0 : ℝ) 1 := fun x => by
    rcases hB x with h | h <;> simp [hp, h]
  have hhm_mem : ∀ x, hm x ∈ Icc (0 : ℝ) 1 := fun x => by
    rcases hB x with h | h <;> simp [hm, h]
  have hEhp : QStab.E hp ≤ 1 / 2 := by
    have : hp = fun x => (1 / 2 : ℝ) + (1 / 2 : ℝ) * g x := by funext x; dsimp [hp]; ring
    rw [this, QStab.E_add, QStab.E_const, QStab.E_smul, hEg]; norm_num
  have hEhm : QStab.E hm ≤ 1 / 2 := by
    have : hm = fun x => (1 / 2 : ℝ) + (-1 / 2 : ℝ) * g x := by funext x; dsimp [hm]; ring
    rw [this, QStab.E_add, QStab.E_const, QStab.E_smul, hEg]; norm_num
  have hThp : ∀ x, QStab.T ρ hp x = (1 + QStab.T ρ g x) / 2 := by
    intro x
    have : hp = fun y => (1 / 2 : ℝ) + (1 / 2 : ℝ) * g y := by funext y; dsimp [hp]; ring
    rw [this, QStab.T_add, QStab.T_const, QStab.T_smul]; ring
  have hThm : ∀ x, QStab.T ρ hm x = (1 - QStab.T ρ g x) / 2 := by
    intro x
    have : hm = fun y => (1 / 2 : ℝ) + (-1 / 2 : ℝ) * g y := by funext y; dsimp [hm]; ring
    rw [this, QStab.T_add, QStab.T_const, QStab.T_smul]; ring
  have hpt : ∀ x, (1 / 2) * max ((1 + |QStab.T ρ g x|) / 2 - τ) 0 =
      (1 / 2) * max (QStab.T ρ hp x - τ) 0 + (1 / 2) * max (QStab.T ρ hm x - τ) 0 := by
    intro x
    rw [hThp x, hThm x]
    set u := QStab.T ρ g x
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu, max_eq_right (by linarith : (1 - u) / 2 - τ ≤ 0)]; ring
    · rw [abs_of_neg hu, max_eq_right (by linarith : (1 + u) / 2 - τ ≤ 0)]
      have hsub : 1 + -u = 1 - u := by ring
      rw [hsub]; ring
  have hEq : QStab.E (fun x => (1 / 2) * max ((1 + |QStab.T ρ g x|) / 2 - τ) 0) =
      (1 / 2) * QStab.E (fun x => max (QStab.T ρ hp x - τ) 0) +
      (1 / 2) * QStab.E (fun x => max (QStab.T ρ hm x - τ) 0) := by
    simp_rw [hpt]
    rw [QStab.E_add, QStab.E_smul, QStab.E_smul]
  rw [hEq]
  linarith [hU hp hhp_mem hEhp, hU hm hhm_mem hEhm]

/-! ## 3. Soundness of `checkClaim4Box` and `checkClaim4Band` -/

/-- Exact Lorenz validity predicate for a single box certificate `bx`. -/
def BoxLorValid (bx : Claim4BoxCert) : Prop :=
  ∀ c ∈ bx.lorenz,
    ∀ {N : ℕ} (h : (Fin N → Bool) → ℝ),
      (∀ x, h x ∈ Icc (0 : ℝ) 1) → QStab.E h ≤ 1 / 2 →
      ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ evalQ bx.rHi →
        QStab.E (fun x => max (QStab.T ρ h x - evalQ c.tau) 0) ≤ evalQ c.uBound

/-- Exact Lorenz validity predicate for a list of boxes. -/
def BoxesLorValid (boxes : List Claim4BoxCert) : Prop :=
  ∀ bx ∈ boxes, BoxLorValid bx

/-- Helper: discharge one `LorCutCert` validity from a `PolySOSCertKron` + `PolyU1DCert`. -/
theorem lorCut_valid_of_polySOSKron {cert : PolySOSCertKron} {u : PolyU1DCert}
    (hcert : checkPolySOSCertKron cert = true) (hu : checkPolyU1DKron cert u = true)
    {rHi tau uBound : QRat}
    (hr : evalQ rHi ≤ (cert.rNum : ℝ) / (cert.rDen : ℝ))
    (hmu : (u.muNum : ℝ) / (u.muDen : ℝ) = 1 / 2)
    (htau : (u.tauNum : ℝ) / (u.tauDen : ℝ) = evalQ tau)
    (huBnd : (u.uNum : ℝ) / (u.uDen : ℝ) ≤ evalQ uBound)
    {N : ℕ} (h : (Fin N → Bool) → ℝ) (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1) (hEh : QStab.E h ≤ 1 / 2)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρhi : ρ ≤ evalQ rHi) :
    QStab.E (fun x => max (QStab.T ρ h x - evalQ tau) 0) ≤ evalQ uBound := by
  rw [← htau]
  refine (lorenz_one_func_of_polySOSKron hcert hu hρ0 (le_trans hρhi hr) hh
    (by rw [hmu]; exact hEh) (by rw [hmu]; norm_num)).trans huBnd

/-- Helper: discharge one `LorCutCert` validity from a `SqrtSOSCertKron` + `SqrtU1DCert`. -/
theorem lorCut_valid_of_sqrtIdealSOSKron {cert : SqrtSOSCertKron} {u : SqrtU1DCert}
    (hcert : checkSqrtSOSCertKron cert = true) (hu : checkSqrtU1DKron cert u = true)
    {rHi tau uBound : QRat}
    (hr : evalQ rHi ≤ (cert.rNum : ℝ) / (cert.rDen : ℝ))
    (hmu : (u.muNum : ℝ) / (u.muDen : ℝ) = 1 / 2)
    (htau : (u.tauNum : ℝ) / (u.tauDen : ℝ) = evalQ tau)
    (huBnd : (u.uNum : ℝ) / (u.uDen : ℝ) ≤ evalQ uBound)
    {N : ℕ} (h : (Fin N → Bool) → ℝ) (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1) (hEh : QStab.E h ≤ 1 / 2)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρhi : ρ ≤ evalQ rHi) :
    QStab.E (fun x => max (QStab.T ρ h x - evalQ tau) 0) ≤ evalQ uBound := by
  rw [← htau]
  refine (lorenz_one_func_of_sqrtIdealSOSKron hcert hu hρ0 (le_trans hρhi hr) hh
    (by rw [hmu]; exact hEh) (by rw [hmu]; norm_num)).trans huBnd

private lemma checkLorCuts_sound {cs : List LorCutCert} (h : checkLorCuts cs = true) :
    ∀ c ∈ cs, qValid c.tau = true ∧ 1 / 2 ≤ evalQ c.tau ∧ evalQ c.tau < 1 ∧
      qValid c.w = true ∧ 0 ≤ evalQ c.w ∧ qValid c.uBound = true ∧ 0 ≤ evalQ c.uBound := by
  induction cs with
  | nil => intro _ hc; nomatch hc
  | cons c rest ih =>
    unfold checkLorCuts at h
    obtain ⟨h1, h⟩ := (c_band_iff _ _).mp h
    obtain ⟨h2, h⟩ := (c_band_iff _ _).mp h
    obtain ⟨h3, h⟩ := (c_band_iff _ _).mp h
    obtain ⟨h4, hrest⟩ := (c_band_iff _ _).mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · obtain ⟨_, hv_t, hle_t⟩ := qLe_sound h1
      obtain ⟨_, _, hlt_t⟩ := qLt_sound h2
      obtain ⟨hv_w, hnn_w⟩ := qNonneg_sound h3
      obtain ⟨hv_u, hnn_u⟩ := qNonneg_sound h4
      have h12 : evalQ ⟨1, 2⟩ = (1 : ℝ) / 2 := by simp [evalQ]
      have h1q : evalQ qOne = 1 := by simp [evalQ, qOne]
      rw [h12] at hle_t; rw [h1q] at hlt_t
      exact ⟨hv_t, hle_t, hlt_t, hv_w, hnn_w, hv_u, hnn_u⟩
    · exact ih hrest x hx'

private noncomputable def evalLorHinges (cs : List LorCutCert) (u : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | c :: rest => (evalQ c.w / 2) * max ((1 + u) / 2 - evalQ c.tau) 0 + evalLorHinges rest u

private lemma sumLorRhs_valid_and_eval {cs : List LorCutCert}
    (hcs : ∀ c ∈ cs, qValid c.w = true ∧ qValid c.uBound = true) :
    qValid (sumLorRhs cs) = true ∧
    evalQ (sumLorRhs cs) = (cs.map fun c => evalQ c.w * evalQ c.uBound).sum := by
  induction cs with
  | nil => exact ⟨by decide, by simp [sumLorRhs, evalQ, qZero]⟩
  | cons c rest ih =>
    have hc := hcs c (List.mem_cons_self ..)
    obtain ⟨hrv, hre⟩ := ih fun r hr => hcs r (List.mem_cons_of_mem _ hr)
    have hmul_v := qMul_valid hc.1 hc.2
    refine ⟨qAdd_valid hmul_v hrv, ?_⟩
    simp only [sumLorRhs, List.map_cons, List.sum_cons]
    rw [evalQ_qAdd hmul_v hrv, evalQ_qMul hc.1 hc.2, hre]

private lemma accumActiveLor_sound {ua ub : QRat} (_hua : qValid ua = true) (_hub : qValid ub = true)
    (cs : List LorCutCert)
    (hcs : ∀ c ∈ cs, qValid c.tau = true ∧ qValid c.w = true)
    (hok : (accumActiveLor ua ub cs).2.2 = true) :
    qValid (accumActiveLor ua ub cs).1 = true ∧
    qValid (accumActiveLor ua ub cs).2.1 = true ∧
    ∀ u ∈ Icc (evalQ ua) (evalQ ub),
      evalQ (accumActiveLor ua ub cs).1 + evalQ (accumActiveLor ua ub cs).2.1 * u =
        evalLorHinges cs u := by
  induction cs with
  | nil =>
    refine ⟨by simp [accumActiveLor, qValid, qZero], by simp [accumActiveLor, qValid, qZero],
      fun u _ => by simp [accumActiveLor, evalLorHinges, evalQ, qZero]⟩
  | cons c rest ih =>
    unfold accumActiveLor at hok ⊢
    dsimp only at hok ⊢
    have hok_true : (accumActiveLor ua ub rest).2.2 = true := by
      cases h0 : (accumActiveLor ua ub rest).2.2
      · simp [h0] at hok
      · rfl
    simp only [hok_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    obtain ⟨ha0_v, ha1_v, hrec_eq⟩ := ih (fun r hr => hcs r (List.mem_cons_of_mem _ hr)) hok_true
    have ⟨ht_v, hw_v⟩ := hcs c (List.mem_cons_self ..)
    have h2v : qValid ⟨2, 1⟩ = true := by decide
    have h1v : qValid qOne = true := by decide
    have h14v : qValid ⟨1, 4⟩ = true := by decide
    have hknot_eq : evalQ (qSub (qMul ⟨2, 1⟩ c.tau) qOne) = 2 * evalQ c.tau - 1 := by
      rw [evalQ_qSub (qMul_valid h2v ht_v) h1v, evalQ_qMul h2v ht_v]
      simp [evalQ, qOne]
    by_cases hle1 : qLe (qSub (qMul ⟨2, 1⟩ c.tau) qOne) ua = true
    · rw [if_pos hle1]
      have hc0_v : qValid (qMul c.w (qMul ⟨1, 4⟩ (qSub qOne (qMul ⟨2, 1⟩ c.tau)))) = true :=
        qMul_valid hw_v (qMul_valid h14v (qSub_valid h1v (qMul_valid h2v ht_v)))
      have hc1_v : qValid (qMul c.w ⟨1, 4⟩) = true := qMul_valid hw_v h14v
      refine ⟨qAdd_valid ha0_v hc0_v, qAdd_valid ha1_v hc1_v, fun u hu => ?_⟩
      dsimp only
      rw [evalQ_qAdd ha0_v hc0_v, evalQ_qAdd ha1_v hc1_v,
          evalQ_qMul hw_v (qMul_valid h14v (qSub_valid h1v (qMul_valid h2v ht_v))),
          evalQ_qMul h14v (qSub_valid h1v (qMul_valid h2v ht_v)),
          evalQ_qSub h1v (qMul_valid h2v ht_v), evalQ_qMul h2v ht_v, evalQ_qMul hw_v h14v]
      have hk_le : 2 * evalQ c.tau - 1 ≤ evalQ ua := by rw [← hknot_eq]; exact (qLe_sound hle1).2.2
      have hpos : 0 ≤ (1 + u) / 2 - evalQ c.tau := by linarith [hu.1]
      simp only [evalLorHinges]
      rw [← hrec_eq u hu, max_eq_left hpos]
      simp only [evalQ, qOne]; ring
    · rw [if_neg hle1] at hok ⊢
      by_cases hle2 : qLe ub (qSub (qMul ⟨2, 1⟩ c.tau) qOne) = true
      · rw [if_pos hle2]
        refine ⟨ha0_v, ha1_v, fun u hu => ?_⟩
        dsimp only
        have hk_ge : evalQ ub ≤ 2 * evalQ c.tau - 1 := by rw [← hknot_eq]; exact (qLe_sound hle2).2.2
        have hnp : (1 + u) / 2 - evalQ c.tau ≤ 0 := by linarith [hu.2]
        simp only [evalLorHinges]
        rw [← hrec_eq u hu, max_eq_right hnp]; ring
      · rw [if_neg hle2] at hok; simp at hok

private lemma checkSeg_sound {bx : Claim4BoxCert} {seg : SegCert}
    (hnu : qValid bx.nu = true) (hu2 : qValid bx.cU2 = true) (hdiff : qValid bx.cDiff = true)
    (hu4 : qValid bx.cU4 = true) (hu6 : qValid bx.cU6 = true) (hrhi : qValid bx.rHi = true)
    (hlor : ∀ c ∈ bx.lorenz, qValid c.tau = true ∧ qValid c.w = true)
    (hseg : checkSeg bx seg = true) :
    qValid ⟨seg.uaNum, seg.segDen⟩ = true ∧ qValid ⟨seg.ubNum, seg.segDen⟩ = true ∧
    ∀ u ∈ Icc (evalQ ⟨seg.uaNum, seg.segDen⟩) (evalQ ⟨seg.ubNum, seg.segDen⟩),
      F9 u ≤ evalQ bx.nu + evalQ bx.cU2 * u ^ 2 +
        evalQ bx.cDiff * (u ^ 2 - evalQ bx.rHi ^ 2 * u) +
        evalQ bx.cU4 * u ^ 4 + evalQ bx.cU6 * u ^ 6 + evalLorHinges bx.lorenz u := by
  unfold checkSeg at hseg
  split_ifs at hseg with hden hlt
  have hden' : 0 < seg.segDen := by
    cases h0 : Nat.blt 0 seg.segDen
    · simp [h0] at hden
    · exact (c_blt_iff _ _).mp h0
  have hlt' : seg.uaNum < seg.ubNum := by
    cases h0 : intLt seg.uaNum seg.ubNum
    · simp [h0] at hlt
    · exact (c_intLt_iff _ _).mp h0
  have hua_v : qValid ⟨seg.uaNum, seg.segDen⟩ = true := (qValid_iff _).mpr hden'
  have hub_v : qValid ⟨seg.ubNum, seg.segDen⟩ = true := (qValid_iff _).mpr hden'
  dsimp only at hseg
  rcases hacc : accumActiveLor ⟨seg.uaNum, seg.segDen⟩ ⟨seg.ubNum, seg.segDen⟩ bx.lorenz with ⟨lor0, lor1, okLor⟩
  rw [hacc] at hseg
  dsimp only at hseg
  have hok_t : okLor = true := by
    cases okLor
    · simp at hseg
    · rfl
  subst hok_t
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hseg
  have hokLor' : (accumActiveLor ⟨seg.uaNum, seg.segDen⟩ ⟨seg.ubNum, seg.segDen⟩ bx.lorenz).2.2 = true := by
    rw [hacc]
  obtain ⟨hlor0_v, hlor1_v, hlor_eq⟩ := accumActiveLor_sound hua_v hub_v bx.lorenz hlor hokLor'
  rw [hacc] at hlor0_v hlor1_v hlor_eq
  dsimp only at hlor0_v hlor1_v hlor_eq
  have hp0_v : qValid (qAdd bx.nu lor0) = true := qAdd_valid hnu hlor0_v
  have hp1_v : qValid (qSub lor1 (qMul bx.cDiff (qSq bx.rHi))) = true :=
    qSub_valid hlor1_v (qMul_valid hdiff (qSq_valid hrhi))
  have hp2_v : qValid (qSub (qAdd bx.cU2 bx.cDiff) ⟨36, 1⟩) = true :=
    qSub_valid (qAdd_valid hu2 hdiff) (by decide)
  have hp4_v : qValid (qSub bx.cU4 ⟨126, 1⟩) = true := qSub_valid hu4 (by decide)
  have hp6_v : qValid (qSub bx.cU6 ⟨84, 1⟩) = true := qSub_valid hu6 (by decide)
  have hp8_v : qValid ⟨-9, 1⟩ = true := by decide
  set p0 := qAdd bx.nu lor0
  set p1 := qSub lor1 (qMul bx.cDiff (qSq bx.rHi))
  set p2 := qSub (qAdd bx.cU2 bx.cDiff) ⟨36, 1⟩
  set p4 := qSub bx.cU4 ⟨126, 1⟩
  set p6 := qSub bx.cU6 ⟨84, 1⟩
  set p8 : QRat := ⟨-9, 1⟩
  set qs := [p0, p1, p2, p4, p6, p8]
  have hqs_v : ∀ q ∈ qs, qValid q = true := by
    intro q hq; simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨hD_pos, _, hD_dvd⟩ := qListLcm_pos_and_dvd 1 (by omega) qs hqs_v
  set D := qListLcm 1 qs
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hpoly_nn := checkPolyNonnegIcc_sound hseg (le_of_lt hlt')
  refine ⟨hua_v, hub_v, fun u hu => ?_⟩
  have hnn := hpoly_nn u hu
  simp only [evalPoly1, Int.cast_zero, zero_add, mul_zero] at hnn
  have hs0 := evalQ_scaleToDen hp0_v (hD_dvd p0 (by simp [qs]))
  have hs1 := evalQ_scaleToDen hp1_v (hD_dvd p1 (by simp [qs]))
  have hs2 := evalQ_scaleToDen hp2_v (hD_dvd p2 (by simp [qs]))
  have hs4 := evalQ_scaleToDen hp4_v (hD_dvd p4 (by simp [qs]))
  have hs6 := evalQ_scaleToDen hp6_v (hD_dvd p6 (by simp [qs]))
  have hs8 := evalQ_scaleToDen hp8_v (hD_dvd p8 (by simp [qs]))
  rw [hs0, hs1, hs2, hs4, hs6, hs8] at hnn
  have hfact : (D : ℝ) * (evalQ p0 + evalQ p1 * u + evalQ p2 * u ^ 2 +
      evalQ p4 * u ^ 4 + evalQ p6 * u ^ 6 + evalQ p8 * u ^ 8) ≥ 0 := by linarith
  have hge0 : 0 ≤ evalQ p0 + evalQ p1 * u + evalQ p2 * u ^ 2 +
      evalQ p4 * u ^ 4 + evalQ p6 * u ^ 6 + evalQ p8 * u ^ 8 :=
    nonneg_of_mul_nonneg_right hfact hDR_pos
  have he0 : evalQ p0 = evalQ bx.nu + evalQ lor0 := evalQ_qAdd hnu hlor0_v
  have he1 : evalQ p1 = evalQ lor1 - evalQ bx.cDiff * evalQ bx.rHi ^ 2 := by
    rw [evalQ_qSub hlor1_v (qMul_valid hdiff (qSq_valid hrhi)), evalQ_qMul hdiff (qSq_valid hrhi), evalQ_qSq hrhi]
  have he2 : evalQ p2 = evalQ bx.cU2 + evalQ bx.cDiff - 36 := by
    rw [evalQ_qSub (qAdd_valid hu2 hdiff) (by decide), evalQ_qAdd hu2 hdiff]; simp [evalQ]
  have he4 : evalQ p4 = evalQ bx.cU4 - 126 := by
    rw [evalQ_qSub hu4 (by decide)]; simp [evalQ]
  have he6 : evalQ p6 = evalQ bx.cU6 - 84 := by
    rw [evalQ_qSub hu6 (by decide)]; simp [evalQ]
  have he8 : evalQ p8 = -9 := by simp [p8, evalQ]
  rw [he0, he1, he2, he4, he6, he8] at hge0
  have hle_lor := hlor_eq u hu
  unfold F9
  linarith

private lemma checkSegsFrom_sound {bx : Claim4BoxCert}
    (hnu : qValid bx.nu = true) (hu2 : qValid bx.cU2 = true) (hdiff : qValid bx.cDiff = true)
    (hu4 : qValid bx.cU4 = true) (hu6 : qValid bx.cU6 = true) (hrhi : qValid bx.rHi = true)
    (hlor : ∀ c ∈ bx.lorenz, qValid c.tau = true ∧ qValid c.w = true)
    (cur : QRat) (segs : List SegCert) (h : checkSegsFrom bx cur segs = true)
    (hne : segs ≠ []) :
    ∀ u ∈ Icc (evalQ cur) 1,
      F9 u ≤ evalQ bx.nu + evalQ bx.cU2 * u ^ 2 +
        evalQ bx.cDiff * (u ^ 2 - evalQ bx.rHi ^ 2 * u) +
        evalQ bx.cU4 * u ^ 4 + evalQ bx.cU6 * u ^ 6 + evalLorHinges bx.lorenz u := by
  induction segs generalizing cur with
  | nil => exact absurd rfl hne
  | cons seg rest ih =>
    unfold checkSegsFrom at h
    obtain ⟨heq_cur, hrest⟩ := (c_band_iff _ _).mp h
    obtain ⟨hseg, htail⟩ := (c_band_iff _ _).mp hrest
    have hcur_eq : evalQ cur = evalQ ⟨seg.uaNum, seg.segDen⟩ := (qEq_sound heq_cur).2.2
    obtain ⟨_, _, hseg_le⟩ := checkSeg_sound hnu hu2 hdiff hu4 hu6 hrhi hlor hseg
    intro u hu
    by_cases hle : u ≤ evalQ ⟨seg.ubNum, seg.segDen⟩
    · exact hseg_le u ⟨by linarith [hu.1, hcur_eq], hle⟩
    · cases rest with
      | nil =>
        unfold checkSegsFrom at htail
        have hub1 : evalQ ⟨seg.ubNum, seg.segDen⟩ = 1 := by
          simpa [evalQ, qOne] using (qEq_sound htail).2.2
        linarith [hu.2]
      | cons seg2 rest2 =>
        exact ih ⟨seg.ubNum, seg.segDen⟩ htail (List.cons_ne_nil _ _) u ⟨le_of_not_ge hle, hu.2⟩

private lemma expect_evalLorHinges_le {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced g) (hB : IsBoolean g) {ρ : ℝ}
    (cs : List LorCutCert)
    (hcuts : ∀ c ∈ cs, 1 / 2 ≤ evalQ c.tau ∧ 0 ≤ evalQ c.w)
    (hvalid : ∀ c ∈ cs, ∀ h : (Fin N → Bool) → ℝ,
      (∀ x, h x ∈ Icc (0 : ℝ) 1) → QStab.E h ≤ 1 / 2 →
      QStab.E (fun x => max (QStab.T ρ h x - evalQ c.tau) 0) ≤ evalQ c.uBound) :
    QStab.E (fun x => evalLorHinges cs |QStab.T ρ g x|) ≤
      (cs.map fun c => evalQ c.w * evalQ c.uBound).sum := by
  induction cs with
  | nil => simp [evalLorHinges, QStab.E_const]
  | cons c rest ih =>
    obtain ⟨htau, hw⟩ := hcuts c (List.mem_cons_self ..)
    have h1 := expect_lorenz_hinge_le hbal hB htau (hvalid c (List.mem_cons_self ..))
    have h2 := ih (fun r hr => hcuts r (List.mem_cons_of_mem _ hr))
      (fun r hr => hvalid r (List.mem_cons_of_mem _ hr))
    have hrew : (fun x => evalLorHinges (c :: rest) |QStab.T ρ g x|) =
        fun x => evalQ c.w * ((1 / 2) * max ((1 + |QStab.T ρ g x|) / 2 - evalQ c.tau) 0) +
          evalLorHinges rest |QStab.T ρ g x| := by
      funext x; simp only [evalLorHinges]; ring
    rw [hrew, QStab.E_add, QStab.E_smul, List.map_cons, List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hw) h2

/-- Soundness of one Claim 4 scalar box certificate `bx` on `ρ ∈ [rLo, rHi]`. -/
theorem checkClaim4Box_sound {bx : Claim4BoxCert}
    (hbx : checkClaim4Box bx = true) (hlor : BoxLorValid bx)
    {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced g) (hB : IsBoolean g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ : ℝ} (hlo : evalQ bx.rLo ≤ ρ) (hhi : ρ ≤ evalQ bx.rHi) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  unfold checkClaim4Box at hbx
  obtain ⟨hokR, hbx⟩ := (c_band_iff _ _).mp hbx
  obtain ⟨hokW, hbx⟩ := (c_band_iff _ _).mp hbx
  obtain ⟨hokU4, hbx⟩ := (c_band_iff _ _).mp hbx
  obtain ⟨hokU6, hbx⟩ := (c_band_iff _ _).mp hbx
  obtain ⟨hcuts, hbx⟩ := (c_band_iff _ _).mp hbx
  obtain ⟨hgap, hsegs⟩ := (c_band_iff _ _).mp hbx
  obtain ⟨hrlo_nn_b, hokR⟩ := (c_band_iff _ _).mp hokR
  obtain ⟨hrlt_b, hrhi1_b⟩ := (c_band_iff _ _).mp hokR
  obtain ⟨hrlo_v, hrlo_nn⟩ := qNonneg_sound hrlo_nn_b
  obtain ⟨_, hrhi_v, hrlt⟩ := qLt_sound hrlt_b
  obtain ⟨_, _, hrhi1⟩ := qLe_sound hrhi1_b
  have h1q : evalQ qOne = 1 := by simp [evalQ, qOne]
  rw [h1q] at hrhi1
  obtain ⟨hnu_v, hokW⟩ := (c_band_iff _ _).mp hokW
  obtain ⟨hu2_b, hokW⟩ := (c_band_iff _ _).mp hokW
  obtain ⟨hdiff_b, hokW⟩ := (c_band_iff _ _).mp hokW
  obtain ⟨hu4_b, hu6_b⟩ := (c_band_iff _ _).mp hokW
  obtain ⟨hu2_v, hu2_nn⟩ := qNonneg_sound hu2_b
  obtain ⟨hdiff_v, hdiff_nn⟩ := qNonneg_sound hdiff_b
  obtain ⟨hu4_v, hu4_nn⟩ := qNonneg_sound hu4_b
  obtain ⟨hu6_v, hu6_nn⟩ := qNonneg_sound hu6_b
  have hcuts_s := checkLorCuts_sound hcuts
  have hρ0 : 0 ≤ ρ := le_trans hrlo_nn hlo
  have hρ1 : ρ ≤ 1 := le_trans hhi hrhi1
  -- Segments non-empty since `evalQ qZero = 0 ≠ 1 = evalQ qOne`
  have hsegs_ne : bx.segs ≠ [] := by
    intro hempty
    rw [hempty] at hsegs
    unfold checkSegsFrom at hsegs
    have h01 := (qEq_sound hsegs).2.2
    simp [evalQ, qZero, qOne] at h01
  have hpt_u := checkSegsFrom_sound hnu_v hu2_v hdiff_v hu4_v hu6_v hrhi_v
    (fun c hc => ⟨(hcuts_s c hc).1, (hcuts_s c hc).2.2.2.1⟩) qZero bx.segs hsegs hsegs_ne
  have h0q : evalQ qZero = 0 := by simp [evalQ, qZero]
  rw [h0q] at hpt_u
  -- Pointwise domination on `x : Fin N → Bool` using `u = |T_ρ g x| ∈ [0, 1]`
  have hpt : ∀ x : Fin N → Bool, F9 (QStab.T ρ g x) ≤
      evalQ bx.nu + evalQ bx.cU2 * QStab.T ρ g x ^ 2 +
      evalQ bx.cDiff * (QStab.T ρ g x ^ 2 - evalQ bx.rHi ^ 2 * |QStab.T ρ g x|) +
      evalQ bx.cU4 * QStab.T ρ g x ^ 4 + evalQ bx.cU6 * QStab.T ρ g x ^ 6 +
      evalLorHinges bx.lorenz |QStab.T ρ g x| := by
    intro x
    have hu_mem : |QStab.T ρ g x| ∈ Icc (0 : ℝ) 1 :=
      ⟨abs_nonneg _, abs_noiseOp_le_one (by rw [abs_of_nonneg hρ0]; exact hρ1) (isBounded_of_isBoolean hB) x⟩
    have hF9_abs : F9 (QStab.T ρ g x) = F9 |QStab.T ρ g x| := by
      unfold F9
      have hsq : |QStab.T ρ g x| ^ 2 = QStab.T ρ g x ^ 2 := sq_abs _
      have h4 : |QStab.T ρ g x| ^ 4 = QStab.T ρ g x ^ 4 := by
        calc |QStab.T ρ g x| ^ 4 = (|QStab.T ρ g x| ^ 2) ^ 2 := by ring
          _ = (QStab.T ρ g x ^ 2) ^ 2 := by rw [hsq]
          _ = QStab.T ρ g x ^ 4 := by ring
      have h6 : |QStab.T ρ g x| ^ 6 = QStab.T ρ g x ^ 6 := by
        calc |QStab.T ρ g x| ^ 6 = (|QStab.T ρ g x| ^ 2) ^ 3 := by ring
          _ = (QStab.T ρ g x ^ 2) ^ 3 := by rw [hsq]
          _ = QStab.T ρ g x ^ 6 := by ring
      have h8 : |QStab.T ρ g x| ^ 8 = QStab.T ρ g x ^ 8 := by
        calc |QStab.T ρ g x| ^ 8 = (|QStab.T ρ g x| ^ 2) ^ 4 := by ring
          _ = (QStab.T ρ g x ^ 2) ^ 4 := by rw [hsq]
          _ = QStab.T ρ g x ^ 8 := by ring
      rw [hsq, h4, h6, h8]
    rw [hF9_abs]
    have h := hpt_u |QStab.T ρ g x| hu_mem
    have hsq : |QStab.T ρ g x| ^ 2 = QStab.T ρ g x ^ 2 := sq_abs _
    have h4 : |QStab.T ρ g x| ^ 4 = QStab.T ρ g x ^ 4 := by
      calc |QStab.T ρ g x| ^ 4 = (|QStab.T ρ g x| ^ 2) ^ 2 := by ring
        _ = (QStab.T ρ g x ^ 2) ^ 2 := by rw [hsq]
        _ = QStab.T ρ g x ^ 4 := by ring
    have h6 : |QStab.T ρ g x| ^ 6 = QStab.T ρ g x ^ 6 := by
      calc |QStab.T ρ g x| ^ 6 = (|QStab.T ρ g x| ^ 2) ^ 3 := by ring
        _ = (QStab.T ρ g x ^ 2) ^ 3 := by rw [hsq]
        _ = QStab.T ρ g x ^ 6 := by ring
    rwa [hsq, h4, h6] at h
  -- Take uniform expectations
  have hE_le : QStab.E (fun x => F9 (QStab.T ρ g x)) ≤
      evalQ bx.nu +
      evalQ bx.cU2 * QStab.E (fun x => QStab.T ρ g x ^ 2) +
      evalQ bx.cDiff * QStab.E (fun x => QStab.T ρ g x ^ 2 - evalQ bx.rHi ^ 2 * |QStab.T ρ g x|) +
      evalQ bx.cU4 * QStab.E (fun x => QStab.T ρ g x ^ 4) +
      evalQ bx.cU6 * QStab.E (fun x => QStab.T ρ g x ^ 6) +
      QStab.E (fun x => evalLorHinges bx.lorenz |QStab.T ρ g x|) := by
    calc QStab.E (fun x => F9 (QStab.T ρ g x))
        ≤ QStab.E (fun x => evalQ bx.nu + evalQ bx.cU2 * QStab.T ρ g x ^ 2 +
            evalQ bx.cDiff * (QStab.T ρ g x ^ 2 - evalQ bx.rHi ^ 2 * |QStab.T ρ g x|) +
            evalQ bx.cU4 * QStab.T ρ g x ^ 4 + evalQ bx.cU6 * QStab.T ρ g x ^ 6 +
            evalLorHinges bx.lorenz |QStab.T ρ g x|) := QStab.E_mono hpt
      _ = _ := by
          rw [QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add, QStab.E_add,
              QStab.E_const, QStab.E_smul, QStab.E_smul, QStab.E_smul, QStab.E_smul]
  -- Bound each of the 5 expectation terms
  have hb_u2 : evalQ bx.cU2 * QStab.E (fun x => QStab.T ρ g x ^ 2) ≤
      evalQ bx.cU2 * ((2 / 5) * evalQ bx.rHi ^ 2 + (3 / 5) * evalQ bx.rHi ^ 4) :=
    mul_le_mul_of_nonneg_left (expect_u2_le hbal hB hW1 hρ0 hhi hrhi1) hu2_nn
  have hb_diff : evalQ bx.cDiff * QStab.E (fun x => QStab.T ρ g x ^ 2 - evalQ bx.rHi ^ 2 * |QStab.T ρ g x|) ≤
      evalQ bx.cDiff * ((2 / 5) * evalQ (r2OneSubRMax bx.rLo bx.rHi)) := by
    refine mul_le_mul_of_nonneg_left ?_ hdiff_nn
    exact (expect_diff_le hbal hB hW1 hρ0 hhi hrhi1).trans
      (mul_le_mul_of_nonneg_left (r2_one_sub_r_le_r2OneSubRMax hrlo_v hrhi_v hrlo_nn hrhi1 hlo hhi) (by norm_num))
  have hb_u4 : evalQ bx.cU4 * QStab.E (fun x => QStab.T ρ g x ^ 4) ≤
      evalQ bx.cU4 * ((6 / 5) * evalQ bx.rHi ^ 2 + (27 / 5) * evalQ bx.rHi ^ 4) ^ 2 := by
    rcases eq_or_lt_of_le hu4_nn with h0 | hpos
    · rw [← h0]; simp
    · have hqpos : qPos bx.cU4 = true := by
        unfold qPos; rw [c_band_iff, c_intPos_iff]
        refine ⟨hu4_v, ?_⟩
        have hnum : (0 : ℝ) < (bx.cU4.num : ℝ) := by
          unfold evalQ at hpos; exact (div_pos_iff_of_pos_right (qValid_pos hu4_v)).mp hpos
        exact_mod_cast hnum
      rw [if_pos hqpos] at hokU4
      have h3r : 3 * evalQ bx.rHi ^ 2 ≤ 1 := by
        have hle := (qLe_sound hokU4).2.2
        rw [evalQ_qMul (by decide) (qSq_valid hrhi_v), evalQ_qSq hrhi_v] at hle
        simpa [evalQ, qOne] using hle
      exact mul_le_mul_of_nonneg_left (expect_u4_le hbal hB hW1 hρ0 hhi h3r) hu4_nn
  have hb_u6 : evalQ bx.cU6 * QStab.E (fun x => QStab.T ρ g x ^ 6) ≤
      evalQ bx.cU6 * (2 * evalQ bx.rHi ^ 2 + 15 * evalQ bx.rHi ^ 4) ^ 3 := by
    rcases eq_or_lt_of_le hu6_nn with h0 | hpos
    · rw [← h0]; simp
    · have hqpos : qPos bx.cU6 = true := by
        unfold qPos; rw [c_band_iff, c_intPos_iff]
        refine ⟨hu6_v, ?_⟩
        have hnum : (0 : ℝ) < (bx.cU6.num : ℝ) := by
          unfold evalQ at hpos; exact (div_pos_iff_of_pos_right (qValid_pos hu6_v)).mp hpos
        exact_mod_cast hnum
      rw [if_pos hqpos] at hokU6
      have h5r : 5 * evalQ bx.rHi ^ 2 ≤ 1 := by
        have hle := (qLe_sound hokU6).2.2
        rw [evalQ_qMul (by decide) (qSq_valid hrhi_v), evalQ_qSq hrhi_v] at hle
        simpa [evalQ, qOne] using hle
      exact mul_le_mul_of_nonneg_left (expect_u6_le hbal hB hW1 hρ0 hhi h5r) hu6_nn
  have hb_lor : QStab.E (fun x => evalLorHinges bx.lorenz |QStab.T ρ g x|) ≤
      (bx.lorenz.map fun c => evalQ c.w * evalQ c.uBound).sum :=
    expect_evalLorHinges_le hbal hB bx.lorenz
      (fun c hc => ⟨(hcuts_s c hc).2.1, (hcuts_s c hc).2.2.2.2.1⟩)
      (fun c hc h hh hEh => hlor c hc h hh hEh hρ0 hhi)
  -- Unpack `checkExpectGap bx = true`
  have hgap_lt : evalQ bx.nu +
      evalQ bx.cU2 * ((2 / 5) * evalQ bx.rHi ^ 2 + (3 / 5) * evalQ bx.rHi ^ 4) +
      evalQ bx.cDiff * ((2 / 5) * evalQ (r2OneSubRMax bx.rLo bx.rHi)) +
      evalQ bx.cU4 * ((6 / 5) * evalQ bx.rHi ^ 2 + (27 / 5) * evalQ bx.rHi ^ 4) ^ 2 +
      evalQ bx.cU6 * (2 * evalQ bx.rHi ^ 2 + 15 * evalQ bx.rHi ^ 4) ^ 3 +
      (bx.lorenz.map fun c => evalQ c.w * evalQ c.uBound).sum < F9 (evalQ bx.rLo) := by
    unfold checkExpectGap at hgap
    dsimp only at hgap
    have hlt_raw := (qLt_sound hgap).2.2
    have hrh2_v := qSq_valid hrhi_v
    have hrh4_v := qSq_valid hrh2_v
    have hc25_v : qValid ⟨2, 5⟩ = true := by decide
    have hc35_v : qValid ⟨3, 5⟩ = true := by decide
    have hc65_v : qValid ⟨6, 5⟩ = true := by decide
    have hc275_v : qValid ⟨27, 5⟩ = true := by decide
    have hc21_v : qValid ⟨2, 1⟩ = true := by decide
    have hc151_v : qValid ⟨15, 1⟩ = true := by decide
    have hs2_v := qAdd_valid (qMul_valid hc25_v hrh2_v) (qMul_valid hc35_v hrh4_v)
    have hr2m_v : qValid (r2OneSubRMax bx.rLo bx.rHi) = true := by
      unfold r2OneSubRMax
      have h1v : qValid qOne = true := by decide
      have hv1 := qMul_valid (qSq_valid hrlo_v) (qSub_valid h1v hrlo_v)
      have hv2 := qMul_valid (qSq_valid hrhi_v) (qSub_valid h1v hrhi_v)
      split_ifs
      · exact qMax_valid (qMax_valid hv1 hv2) (by decide)
      · exact qMax_valid hv1 hv2
    have hdiff_rhs_v := qMul_valid hdiff_v (qMul_valid hc25_v hr2m_v)
    have hs24_v := qAdd_valid (qMul_valid hc65_v hrh2_v) (qMul_valid hc275_v hrh4_v)
    have hu4_rhs_v := qMul_valid hu4_v (qSq_valid hs24_v)
    have hs26_v := qAdd_valid (qMul_valid hc21_v hrh2_v) (qMul_valid hc151_v hrh4_v)
    have hu6_rhs_v := qMul_valid hu6_v (qCube_valid hs26_v)
    obtain ⟨hlor_v, hlor_ev⟩ := sumLorRhs_valid_and_eval
      (fun c hc => ⟨(hcuts_s c hc).2.2.2.1, (hcuts_s c hc).2.2.2.2.2.1⟩)
    rw [evalQ_f9Q hrlo_v,
        evalQ_qAdd hnu_v (qAdd_valid (qMul_valid hu2_v hs2_v)
          (qAdd_valid hdiff_rhs_v (qAdd_valid hu4_rhs_v (qAdd_valid hu6_rhs_v hlor_v)))),
        evalQ_qAdd (qMul_valid hu2_v hs2_v)
          (qAdd_valid hdiff_rhs_v (qAdd_valid hu4_rhs_v (qAdd_valid hu6_rhs_v hlor_v))),
        evalQ_qAdd hdiff_rhs_v (qAdd_valid hu4_rhs_v (qAdd_valid hu6_rhs_v hlor_v)),
        evalQ_qAdd hu4_rhs_v (qAdd_valid hu6_rhs_v hlor_v),
        evalQ_qAdd hu6_rhs_v hlor_v,
        evalQ_qMul hu2_v hs2_v,
        evalQ_qAdd (qMul_valid hc25_v hrh2_v) (qMul_valid hc35_v hrh4_v),
        evalQ_qMul hc25_v hrh2_v, evalQ_qMul hc35_v hrh4_v,
        evalQ_qMul hdiff_v (qMul_valid hc25_v hr2m_v), evalQ_qMul hc25_v hr2m_v,
        evalQ_qMul hu4_v (qSq_valid hs24_v), evalQ_qSq hs24_v,
        evalQ_qAdd (qMul_valid hc65_v hrh2_v) (qMul_valid hc275_v hrh4_v),
        evalQ_qMul hc65_v hrh2_v, evalQ_qMul hc275_v hrh4_v,
        evalQ_qMul hu6_v (qCube_valid hs26_v), evalQ_qCube hs26_v,
        evalQ_qAdd (qMul_valid hc21_v hrh2_v) (qMul_valid hc151_v hrh4_v),
        evalQ_qMul hc21_v hrh2_v, evalQ_qMul hc151_v hrh4_v,
        evalQ_qSq hrh2_v, evalQ_qSq hrhi_v, hlor_ev] at hlt_raw
    have hc25 : evalQ ⟨2, 5⟩ = (2 : ℝ) / 5 := by simp [evalQ]
    have hc35 : evalQ ⟨3, 5⟩ = (3 : ℝ) / 5 := by simp [evalQ]
    have hc65 : evalQ ⟨6, 5⟩ = (6 : ℝ) / 5 := by simp [evalQ]
    have hc275 : evalQ ⟨27, 5⟩ = (27 : ℝ) / 5 := by simp [evalQ]
    have hc21 : evalQ ⟨2, 1⟩ = 2 := by simp [evalQ]
    have hc151 : evalQ ⟨15, 1⟩ = 15 := by simp [evalQ]
    rw [hc25, hc35, hc65, hc275, hc21, hc151] at hlt_raw
    have hpow4 : (evalQ bx.rHi ^ 2) ^ 2 = evalQ bx.rHi ^ 4 := by ring
    rw [hpow4] at hlt_raw
    linarith
  -- Monotonicity of `F9` on `[0, ∞)` gives `F9 (evalQ bx.rLo) ≤ F9 ρ`
  have hF9_mono : F9 (evalQ bx.rLo) ≤ F9 ρ := by
    unfold F9
    have h2 : evalQ bx.rLo ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hrlo_nn hlo 2
    have h4 : evalQ bx.rLo ^ 4 ≤ ρ ^ 4 := pow_le_pow_left₀ hrlo_nn hlo 4
    have h6 : evalQ bx.rLo ^ 6 ≤ ρ ^ 6 := pow_le_pow_left₀ hrlo_nn hlo 6
    have h8 : evalQ bx.rLo ^ 8 ≤ ρ ^ 8 := pow_le_pow_left₀ hrlo_nn hlo 8
    linarith
  rw [expect_eq_qstab]
  simp_rw [noiseOp_eq_qstab]
  linarith

/-- Soundness of a contiguous band `checkClaim4Band cur target boxes = true`. -/
theorem checkClaim4Band_sound {cur target : QRat} {boxes : List Claim4BoxCert}
    (hband : checkClaim4Band cur target boxes = true) (hlor : BoxesLorValid boxes)
    (hne : boxes ≠ [])
    {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced g) (hB : IsBoolean g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ : ℝ} (hlo : evalQ cur ≤ ρ) (hhi : ρ ≤ evalQ target) :
    expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ := by
  induction boxes generalizing cur with
  | nil => exact absurd rfl hne
  | cons bx rest ih =>
    unfold checkClaim4Band at hband
    obtain ⟨heq_lo, hband⟩ := (c_band_iff _ _).mp hband
    obtain ⟨hbx, hrest⟩ := (c_band_iff _ _).mp hband
    have hcur_eq : evalQ cur = evalQ bx.rLo := (qEq_sound heq_lo).2.2
    by_cases hle : ρ ≤ evalQ bx.rHi
    · exact checkClaim4Box_sound hbx (hlor bx (List.mem_cons_self ..)) hbal hB hW1
        (by linarith) hle
    · cases rest with
      | nil =>
        unfold checkClaim4Band at hrest
        have ht_eq : evalQ bx.rHi = evalQ target := (qEq_sound hrest).2.2
        linarith
      | cons bx2 rest2 =>
        exact ih hrest (fun b hb => hlor b (List.mem_cons_of_mem _ hb)) (List.cons_ne_nil _ _)
          (le_of_not_ge hle)

end Claim4Sound

/-! ## 5. Complete Claim 4 Scalar Bands (`[3/20, 1/4]` & `[42/100, 99/100]`) -/

section Claim4Bands

private def checkCutMatches3 (tau0 u0 tau1 u1 tau2 u2 : QRat) (c : LorCutCert) : Bool :=
  (qEq tau0 c.tau && qLe u0 c.uBound) ||
  (qEq tau1 c.tau && qLe u1 c.uBound) ||
  (qEq tau2 c.tau && qLe u2 c.uBound)

private def checkBoxMatches3 (rAnc tau0 u0 tau1 u1 tau2 u2 : QRat) (bx : Claim4BoxCert) : Bool :=
  qLe bx.rHi rAnc && bx.lorenz.all (checkCutMatches3 tau0 u0 tau1 u1 tau2 u2)

private lemma boxesLorValid_append {xs ys : List Claim4BoxCert}
    (hx : BoxesLorValid xs) (hy : BoxesLorValid ys) : BoxesLorValid (xs ++ ys) := by
  intro bx hbx
  rcases List.mem_append.mp hbx with h | h
  · exact hx bx h
  · exact hy bx h

private lemma boxesLorValid_nil_lorenz {bxs : List Claim4BoxCert}
    (h : bxs.all (fun bx => bx.lorenz.isEmpty) = true) : BoxesLorValid bxs := by
  intro bx hbx c hc
  have hEmpty : bx.lorenz.isEmpty = true := List.all_eq_true.mp h bx hbx
  cases hL : bx.lorenz with
  | nil => rw [hL] at hc; cases hc
  | cons _ _ => rw [hL] at hEmpty; simp at hEmpty

private lemma boxesLorValid_of_polyAnchor3 {cert : PolySOSCertKron} {u0 u1 u2 : PolyU1DCert}
    (hcert : checkPolySOSCertKron cert = true)
    (hu0 : checkPolyU1DKron cert u0 = true)
    (hu1 : checkPolyU1DKron cert u1 = true)
    (hu2 : checkPolyU1DKron cert u2 = true)
    (hmu0 : qEq ⟨u0.muNum, u0.muDen⟩ ⟨1, 2⟩ = true)
    (hmu1 : qEq ⟨u1.muNum, u1.muDen⟩ ⟨1, 2⟩ = true)
    (hmu2 : qEq ⟨u2.muNum, u2.muDen⟩ ⟨1, 2⟩ = true)
    {bxs : List Claim4BoxCert}
    (hall : bxs.all (checkBoxMatches3 ⟨cert.rNum, cert.rDen⟩
      ⟨u0.tauNum, u0.tauDen⟩ ⟨u0.uNum, u0.uDen⟩
      ⟨u1.tauNum, u1.tauDen⟩ ⟨u1.uNum, u1.uDen⟩
      ⟨u2.tauNum, u2.tauDen⟩ ⟨u2.uNum, u2.uDen⟩) = true) :
    BoxesLorValid bxs := by
  have hm0 : (u0.muNum : ℝ) / (u0.muDen : ℝ) = 1 / 2 := by
    simpa [evalQ] using (qEq_sound hmu0).2.2
  have hm1 : (u1.muNum : ℝ) / (u1.muDen : ℝ) = 1 / 2 := by
    simpa [evalQ] using (qEq_sound hmu1).2.2
  have hm2 : (u2.muNum : ℝ) / (u2.muDen : ℝ) = 1 / 2 := by
    simpa [evalQ] using (qEq_sound hmu2).2.2
  intro bx hbx c hc N h hh hEh ρ hρ0 hρhi
  have hmb : checkBoxMatches3 ⟨cert.rNum, cert.rDen⟩
      ⟨u0.tauNum, u0.tauDen⟩ ⟨u0.uNum, u0.uDen⟩
      ⟨u1.tauNum, u1.tauDen⟩ ⟨u1.uNum, u1.uDen⟩
      ⟨u2.tauNum, u2.tauDen⟩ ⟨u2.uNum, u2.uDen⟩ bx = true :=
    List.all_eq_true.mp hall bx hbx
  unfold checkBoxMatches3 at hmb
  rw [Bool.and_eq_true] at hmb
  have hr : evalQ bx.rHi ≤ (cert.rNum : ℝ) / (cert.rDen : ℝ) := by
    simpa [evalQ] using (qLe_sound hmb.1).2.2
  have hmc : checkCutMatches3 ⟨u0.tauNum, u0.tauDen⟩ ⟨u0.uNum, u0.uDen⟩
      ⟨u1.tauNum, u1.tauDen⟩ ⟨u1.uNum, u1.uDen⟩
      ⟨u2.tauNum, u2.tauDen⟩ ⟨u2.uNum, u2.uDen⟩ c = true :=
    List.all_eq_true.mp hmb.2 c hc
  unfold checkCutMatches3 at hmc
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hmc
  rcases hmc with (⟨ht, hu⟩ | ⟨ht, hu⟩) | ⟨ht, hu⟩
  · exact lorCut_valid_of_polySOSKron hcert hu0 hr hm0
      (by simpa [evalQ] using (qEq_sound ht).2.2)
      (by simpa [evalQ] using (qLe_sound hu).2.2) h hh hEh hρ0 hρhi
  · exact lorCut_valid_of_polySOSKron hcert hu1 hr hm1
      (by simpa [evalQ] using (qEq_sound ht).2.2)
      (by simpa [evalQ] using (qLe_sound hu).2.2) h hh hEh hρ0 hρhi
  · exact lorCut_valid_of_polySOSKron hcert hu2 hr hm2
      (by simpa [evalQ] using (qEq_sound ht).2.2)
      (by simpa [evalQ] using (qLe_sound hu).2.2) h hh hEh hρ0 hρhi

private lemma boxesLorValid_of_sqrtAnchor3 {cert : SqrtSOSCertKron} {u0 u1 u2 : SqrtU1DCert}
    (hcert : checkSqrtSOSCertKron cert = true)
    (hu0 : checkSqrtU1DKron cert u0 = true)
    (hu1 : checkSqrtU1DKron cert u1 = true)
    (hu2 : checkSqrtU1DKron cert u2 = true)
    (hmu0 : qEq ⟨u0.muNum, u0.muDen⟩ ⟨1, 2⟩ = true)
    (hmu1 : qEq ⟨u1.muNum, u1.muDen⟩ ⟨1, 2⟩ = true)
    (hmu2 : qEq ⟨u2.muNum, u2.muDen⟩ ⟨1, 2⟩ = true)
    {bxs : List Claim4BoxCert}
    (hall : bxs.all (checkBoxMatches3 ⟨cert.rNum, cert.rDen⟩
      ⟨u0.tauNum, u0.tauDen⟩ ⟨u0.uNum, u0.uDen⟩
      ⟨u1.tauNum, u1.tauDen⟩ ⟨u1.uNum, u1.uDen⟩
      ⟨u2.tauNum, u2.tauDen⟩ ⟨u2.uNum, u2.uDen⟩) = true) :
    BoxesLorValid bxs := by
  have hm0 : (u0.muNum : ℝ) / (u0.muDen : ℝ) = 1 / 2 := by
    simpa [evalQ] using (qEq_sound hmu0).2.2
  have hm1 : (u1.muNum : ℝ) / (u1.muDen : ℝ) = 1 / 2 := by
    simpa [evalQ] using (qEq_sound hmu1).2.2
  have hm2 : (u2.muNum : ℝ) / (u2.muDen : ℝ) = 1 / 2 := by
    simpa [evalQ] using (qEq_sound hmu2).2.2
  intro bx hbx c hc N h hh hEh ρ hρ0 hρhi
  have hmb : checkBoxMatches3 ⟨cert.rNum, cert.rDen⟩
      ⟨u0.tauNum, u0.tauDen⟩ ⟨u0.uNum, u0.uDen⟩
      ⟨u1.tauNum, u1.tauDen⟩ ⟨u1.uNum, u1.uDen⟩
      ⟨u2.tauNum, u2.tauDen⟩ ⟨u2.uNum, u2.uDen⟩ bx = true :=
    List.all_eq_true.mp hall bx hbx
  unfold checkBoxMatches3 at hmb
  rw [Bool.and_eq_true] at hmb
  have hr : evalQ bx.rHi ≤ (cert.rNum : ℝ) / (cert.rDen : ℝ) := by
    simpa [evalQ] using (qLe_sound hmb.1).2.2
  have hmc : checkCutMatches3 ⟨u0.tauNum, u0.tauDen⟩ ⟨u0.uNum, u0.uDen⟩
      ⟨u1.tauNum, u1.tauDen⟩ ⟨u1.uNum, u1.uDen⟩
      ⟨u2.tauNum, u2.tauDen⟩ ⟨u2.uNum, u2.uDen⟩ c = true :=
    List.all_eq_true.mp hmb.2 c hc
  unfold checkCutMatches3 at hmc
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hmc
  rcases hmc with (⟨ht, hu⟩ | ⟨ht, hu⟩) | ⟨ht, hu⟩
  · exact lorCut_valid_of_sqrtIdealSOSKron hcert hu0 hr hm0
      (by simpa [evalQ] using (qEq_sound ht).2.2)
      (by simpa [evalQ] using (qLe_sound hu).2.2) h hh hEh hρ0 hρhi
  · exact lorCut_valid_of_sqrtIdealSOSKron hcert hu1 hr hm1
      (by simpa [evalQ] using (qEq_sound ht).2.2)
      (by simpa [evalQ] using (qLe_sound hu).2.2) h hh hEh hρ0 hρhi
  · exact lorCut_valid_of_sqrtIdealSOSKron hcert hu2 hr hm2
      (by simpa [evalQ] using (qEq_sound ht).2.2)
      (by simpa [evalQ] using (qLe_sound hu).2.2) h hh hEh hρ0 hρhi

private lemma lowBand_lorValid : BoxesLorValid Claim4ScalarDataLow.lowBandBoxes :=
  boxesLorValid_nil_lorenz (by decide +kernel)

private lemma highPure_lorValid : BoxesLorValid Claim4ScalarDataHighPure.highPureBoxes :=
  boxesLorValid_nil_lorenz (by decide +kernel)

private lemma highLor_lorValid : BoxesLorValid Claim4ScalarDataHighLor.highLorBoxes := by
  open Claim4ScalarDataHighLor in
  have hA14 : BoxesLorValid [lorBx0, lorBx1, lorBx2] :=
    boxesLorValid_of_sqrtAnchor3 Claim4ScalarDataA14.cert_ok
      Claim4ScalarDataA14.u1d_0_ok Claim4ScalarDataA14.u1d_1_ok Claim4ScalarDataA14.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA13 : BoxesLorValid [lorBx3, lorBx4, lorBx5] :=
    boxesLorValid_of_sqrtAnchor3 Claim4ScalarDataA13.cert_ok
      Claim4ScalarDataA13.u1d_0_ok Claim4ScalarDataA13.u1d_1_ok Claim4ScalarDataA13.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA12 : BoxesLorValid [lorBx6, lorBx7, lorBx8, lorBx9, lorBx10, lorBx11] :=
    boxesLorValid_of_sqrtAnchor3 Claim4ScalarDataA12.cert_ok
      Claim4ScalarDataA12.u1d_0_ok Claim4ScalarDataA12.u1d_1_ok Claim4ScalarDataA12.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA11 : BoxesLorValid [lorBx12, lorBx13, lorBx14, lorBx15, lorBx16, lorBx17] :=
    boxesLorValid_of_sqrtAnchor3 Claim4ScalarDataA11.cert_ok
      Claim4ScalarDataA11.u1d_0_ok Claim4ScalarDataA11.u1d_1_ok Claim4ScalarDataA11.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA10 : BoxesLorValid [lorBx18, lorBx19, lorBx20, lorBx21, lorBx22, lorBx23] :=
    boxesLorValid_of_sqrtAnchor3 Claim4ScalarDataA10.cert_ok
      Claim4ScalarDataA10.u1d_0_ok Claim4ScalarDataA10.u1d_1_ok Claim4ScalarDataA10.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA9 : BoxesLorValid [lorBx24, lorBx25, lorBx26] :=
    boxesLorValid_of_sqrtAnchor3 Claim4ScalarDataA9.cert_ok
      Claim4ScalarDataA9.u1d_0_ok Claim4ScalarDataA9.u1d_1_ok Claim4ScalarDataA9.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA8 : BoxesLorValid [lorBx27, lorBx28, lorBx29] :=
    boxesLorValid_of_sqrtAnchor3 Claim4ScalarDataA8.cert_ok
      Claim4ScalarDataA8.u1d_0_ok Claim4ScalarDataA8.u1d_1_ok Claim4ScalarDataA8.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA7 : BoxesLorValid [lorBx30, lorBx31, lorBx32, lorBx33, lorBx34, lorBx35] :=
    boxesLorValid_of_sqrtAnchor3 Claim4ScalarDataA7.cert_ok
      Claim4ScalarDataA7.u1d_0_ok Claim4ScalarDataA7.u1d_1_ok Claim4ScalarDataA7.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA6 : BoxesLorValid [lorBx36, lorBx37, lorBx38] :=
    boxesLorValid_of_sqrtAnchor3 Claim4ScalarDataA6.cert_ok
      Claim4ScalarDataA6.u1d_0_ok Claim4ScalarDataA6.u1d_1_ok Claim4ScalarDataA6.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA5 : BoxesLorValid [lorBx39, lorBx40, lorBx41] :=
    boxesLorValid_of_polyAnchor3 Claim4ScalarDataA5.cert_ok
      Claim4ScalarDataA5.u1d_0_ok Claim4ScalarDataA5.u1d_1_ok Claim4ScalarDataA5.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA4 : BoxesLorValid [lorBx42, lorBx43, lorBx44] :=
    boxesLorValid_of_polyAnchor3 Claim4ScalarDataA4.cert_ok
      Claim4ScalarDataA4.u1d_0_ok Claim4ScalarDataA4.u1d_1_ok Claim4ScalarDataA4.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA3 : BoxesLorValid [lorBx45, lorBx46, lorBx47, lorBx48] :=
    boxesLorValid_of_polyAnchor3 Claim4ScalarDataA3.cert_ok
      Claim4ScalarDataA3.u1d_0_ok Claim4ScalarDataA3.u1d_1_ok Claim4ScalarDataA3.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA2 : BoxesLorValid [lorBx49, lorBx50, lorBx51] :=
    boxesLorValid_of_polyAnchor3 Claim4ScalarDataA2.cert_ok
      Claim4ScalarDataA2.u1d_0_ok Claim4ScalarDataA2.u1d_1_ok Claim4ScalarDataA2.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA1 : BoxesLorValid [lorBx52, lorBx53, lorBx54, lorBx55, lorBx56] :=
    boxesLorValid_of_polyAnchor3 Claim4ScalarDataA1.cert_ok
      Claim4ScalarDataA1.u1d_0_ok Claim4ScalarDataA1.u1d_1_ok Claim4ScalarDataA1.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hA0 : BoxesLorValid [lorBx57, lorBx58, lorBx59, lorBx60, lorBx61, lorBx62, lorBx63] :=
    boxesLorValid_of_polyAnchor3 Claim4ScalarDataA0.cert_ok
      Claim4ScalarDataA0.u1d_0_ok Claim4ScalarDataA0.u1d_1_ok Claim4ScalarDataA0.u1d_2_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hsplit : Claim4ScalarDataHighLor.highLorBoxes =
      [lorBx0, lorBx1, lorBx2] ++ [lorBx3, lorBx4, lorBx5] ++
      [lorBx6, lorBx7, lorBx8, lorBx9, lorBx10, lorBx11] ++
      [lorBx12, lorBx13, lorBx14, lorBx15, lorBx16, lorBx17] ++
      [lorBx18, lorBx19, lorBx20, lorBx21, lorBx22, lorBx23] ++
      [lorBx24, lorBx25, lorBx26] ++ [lorBx27, lorBx28, lorBx29] ++
      [lorBx30, lorBx31, lorBx32, lorBx33, lorBx34, lorBx35] ++
      [lorBx36, lorBx37, lorBx38] ++ [lorBx39, lorBx40, lorBx41] ++
      [lorBx42, lorBx43, lorBx44] ++ [lorBx45, lorBx46, lorBx47, lorBx48] ++
      [lorBx49, lorBx50, lorBx51] ++ [lorBx52, lorBx53, lorBx54, lorBx55, lorBx56] ++
      [lorBx57, lorBx58, lorBx59, lorBx60, lorBx61, lorBx62, lorBx63] := rfl
  rw [hsplit]
  exact boxesLorValid_append (boxesLorValid_append (boxesLorValid_append
    (boxesLorValid_append (boxesLorValid_append (boxesLorValid_append
    (boxesLorValid_append (boxesLorValid_append (boxesLorValid_append
    (boxesLorValid_append (boxesLorValid_append (boxesLorValid_append
    (boxesLorValid_append (boxesLorValid_append hA14 hA13) hA12) hA11) hA10)
    hA9) hA8) hA7) hA6) hA5) hA4) hA3) hA2) hA1) hA0

/-- **Claim 4 Low Scalar Band (`ρ ∈ [3/20, 1/4]`, Proposition 2.4)**:
For every balanced Boolean function `g : (Fin N → Bool) → ℝ` with `W₁(g) ≤ 2/5` and every
`ρ ∈ [3/20, 1/4]`, `E[F₉(T_ρ g)] < F₉(ρ)`. -/
theorem claim4_low_scalar_strict {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ : ℝ} (hρ_lo : 3 / 20 ≤ ρ) (hρ_hi : ρ ≤ 1 / 4) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  exact checkClaim4Band_sound Claim4ScalarDataLow.lowBand_ok lowBand_lorValid
    (by decide) hbal hB hW1
    (by simpa [evalQ] using hρ_lo) (by simpa [evalQ] using hρ_hi)

/-- **Claim 4 High Scalar Band (`ρ ∈ [42/100, 99/100]`, Proposition 2.4)**:
For every balanced Boolean function `g : (Fin N → Bool) → ℝ` with `W₁(g) ≤ 2/5` and every
`ρ ∈ [42/100, 99/100]`, `E[F₉(T_ρ g)] < F₉(ρ)`. -/
theorem claim4_high_scalar_strict {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hbal : YuQ9.Spec.IsBalanced g) (hB : YuQ9.Spec.IsBoolean g) (hW1 : QStab.W1 g ≤ 2 / 5)
    {ρ : ℝ} (hρ_lo : 42 / 100 ≤ ρ) (hρ_hi : ρ ≤ 99 / 100) :
    YuQ9.Spec.expect (fun x => YuQ9.Spec.F9 (YuQ9.Spec.noiseOp ρ g x)) < YuQ9.Spec.F9 ρ := by
  rcases le_or_gt ρ (17 / 25) with hle | hgt
  · exact checkClaim4Band_sound Claim4ScalarDataHighLor.highLor_ok highLor_lorValid
      (by decide) hbal hB hW1
      (by have : evalQ ⟨21, 50⟩ = (42 : ℝ) / 100 := by unfold evalQ; norm_num
          linarith)
      (by have : evalQ ⟨17, 25⟩ = (17 : ℝ) / 25 := by unfold evalQ; norm_num
          linarith)
  · exact checkClaim4Band_sound Claim4ScalarDataHighPure.highPure_ok highPure_lorValid
      (by decide) hbal hB hW1
      (by have : evalQ ⟨17, 25⟩ = (17 : ℝ) / 25 := by unfold evalQ; norm_num
          linarith)
      (by have : evalQ ⟨99, 100⟩ = (99 : ℝ) / 100 := by unfold evalQ; norm_num
          linarith)

end Claim4Bands

end YuQ9.Exterior


