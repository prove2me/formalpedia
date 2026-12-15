-- Prove2me | Definitions.hex_04.hex_b1.Def_YuHalf_F1331
-- name    : YuHalf_F1331
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T03:08:13.322355+00:00
-- url     : https://prove2.me/theorems/04b174d7-6b4e-577d-891c-d190e4b72d71

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Set.Defs
import Definitions.hex_9a.hex_3f.Def_YuHalf_F1330
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Check2.Reg4_4a`: Leaf Soundness for Check 2 Region 4a (`checkReg4aLeaf`)

Proves `checkReg4aLeaf_sound`: on any leaf `(ma, mb, za, zb, dlB, dhB)` with exact spatial
endpoints and `LeafDBounds dlB dhB d`, if `checkReg4aLeaf b.al.toB b.mu.toB ... tag = true`
and `(m, z, d)` lies in the leaf box with `0 < z`, then `TwoPtIneq b.alR b.muR b.lamR (m - z/2) (m + z/2) d`
holds.
* `tag == 0`: 1st-order centered form on `Q(m', z')` using order-4 `GTaylor4` enclosures and
  integral-free symmetric MVT remainder bounds (`symm_diff_eq_deriv2`, `symm_chord_rem_bound`,
  `symm_diff_z_deriv_bound`).
* `tag == 1`: 0th-order fallback using `psiJet` / `w0_kern` corner second-derivative identity
  when `p₁_hi ≤ 1/16` or `-G''/2` via `GJet` otherwise.
-/

namespace YuHalf.Check2

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval
open YuHalf.Kernel

private theorem sum_pos_of_midPt_pos {za zb : B} (hza : ExactPt za) (hzb : ExactPt zb)
    (hpos : 0 < (B.midPt za zb).mid) :
    0 < za.lbOf + zb.ubOf := by
  rw [hza.lbOf_eq_mid, hzb.ubOf_eq_mid]
  unfold B.midPt B.mid at hpos
  unfold B.mid
  dsimp only [] at hpos
  have hsh : Nat.shiftRight (Nat.add za.M zb.M) 1 = (za.M + zb.M) / 2 := by
    simp only [Nat.add_eq]
    exact Nat.shiftRight_eq_div_pow _ 1
  rw [hsh] at hpos
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have h1 : (2 : ℝ) ^ 192 < (((za.M + zb.M) / 2 : ℕ) : ℝ) := by
    have := mul_pos hpos hS
    have eq : ((((za.M + zb.M) / 2 : ℕ) : ℝ) - 2 ^ 192) / 2 ^ 96 * 2 ^ 96 =
        (((za.M + zb.M) / 2 : ℕ) : ℝ) - 2 ^ 192 := by field_simp
    linarith
  have hle_div : (((za.M + zb.M) / 2 : ℕ) : ℝ) ≤ ((za.M : ℝ) + zb.M) / 2 := by
    have hnat : ((za.M + zb.M) / 2) * 2 ≤ za.M + zb.M := Nat.div_mul_le_self _ 2
    have hreal : (((za.M + zb.M) / 2 : ℕ) : ℝ) * 2 ≤ (za.M : ℝ) + zb.M := by exact_mod_cast hnat
    linarith
  have hsum : 2 * (2 : ℝ) ^ 192 < (za.M : ℝ) + zb.M := by linarith
  have eq_add : ((za.M : ℝ) - 2 ^ 192) / 2 ^ 96 + ((zb.M : ℝ) - 2 ^ 192) / 2 ^ 96 =
      ((za.M : ℝ) + zb.M - 2 * 2 ^ 192) / 2 ^ 96 := by ring
  rw [eq_add]
  exact div_pos (by linarith) hS

private theorem exists_absMax_bound {a : B} (hok : a.ok = true) :
    ∃ M : ℝ, Bmem a.absMax M ∧ (∀ x, Bmem a x → 0 ≤ M ∧ |x| ≤ M) :=
  ⟨a.absMax.mid, Bmem_mid a.absMax, fun _ hx =>
    ⟨(B.absMax_spec (hx hok)).2.2.1, (B.absMax_spec (hx hok)).2.2.2⟩⟩

private theorem exists_lbOf {a : B} (hok : a.ok = true) :
    ∃ lo : ℝ, Bmem a.lowerBall lo ∧ (∀ x, Bmem a x → lo ≤ x) :=
  ⟨a.lbOf, Bmem_lowerBall_lbOf a, fun x hx => (Bin_iff_Icc a x).mp (hx hok) |>.1⟩

private theorem exists_triple {α β γ : Type*} (p : α × β × γ) :
    ∃ a b c, p = (a, b, c) := by
  rcases p with ⟨a, b, c⟩
  exact ⟨a, b, c, rfl⟩

private def m20Corner (twS p1Hi : B) : B :=
  let (a, b, c) := psiJet twS
  let w0d := B.div (B.add (B.add (B.mul B.three a) (B.mul (B.mul B.five twS) b))
    (B.mul (B.sq twS) c)) B.four
  B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))

private theorem m20Corner_eq (twS p1Hi pj0 pj1 pj2 : B) (hPj : psiJet twS = (pj0, pj1, pj2)) :
    m20Corner twS p1Hi =
      (let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
         (B.mul (B.sq twS) pj2)) B.four
       B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))) := by
  unfold m20Corner
  rw [hPj]

set_option maxHeartbeats 600000 in
theorem checkReg4aLeaf_sound {b : BandSpec} (hb : b.Valid)
    {ma mb za zb dlB dhB : B} {tag : Nat} {m z d : ℝ}
    (hd0 : 0 < d) (hz0 : 0 < z)
    (hExM : ExactPt ma ∧ ExactPt mb)
    (hExZ : ExactPt za ∧ ExactPt zb)
    (hD : LeafDBounds dlB dhB d)
    (hEval : checkReg4aLeaf b.al.toB b.mu.toB ma mb za zb dlB dhB tag = true)
    (hBox : Box3 ma mb za zb dlB dhB m z d) :
    TwoPtIneq b.alR b.muR b.lamR (m - z / 2) (m + z / 2) d := by
  set alB := b.al.toB
  set muB := b.mu.toB
  have hal_mem : Bmem alB b.alR := Bmem_RatPair_toB b.al
  have hmu_mem : Bmem muB b.muR := Bmem_RatPair_toB b.mu
  have hal0 : 0 < b.alR := by linarith [hb.al_gt_half]
  have hal1 : 0 < 1 - b.alR := by linarith [hb.al_lt_one]
  have hmu0 : 0 < b.muR := hb.mu_pos
  have hlam0 : 0 < b.lamR := lt_trans hb.mu_pos hb.mu_lt_lam
  have hcL_pos : 0 < cL_real := by unfold cL_real; norm_num
  have h4cL_pos : 0 < 4 * cL_real := by positivity
  have hs_pos : 0 < s_real d := s_real_pos hd0 (by linarith [hD.d_le_dh, hD.dh_le])

  set maR := ma.lbOf
  set mbR := mb.ubOf
  set zaR := za.lbOf
  set zbR := zb.ubOf
  set dhR := dhB.ubOf
  have hm_box : maR ≤ m ∧ m ≤ mbR := hBox.1
  have hz_box : zaR ≤ z ∧ z ≤ zbR := hBox.2.1
  have hma_mem : Bmem ma maR := Bmem_lbOf ma
  have hmb_mem : Bmem mb mbR := Bmem_ubOf mb
  have hza_mem : Bmem za zaR := Bmem_lbOf za
  have hzb_mem : Bmem zb zbR := Bmem_ubOf zb
  have hdh_mem : Bmem dhB dhR := Bmem_ubOf dhB

  let mm := B.midPt ma mb
  let zm := B.midPt za zb
  set mmR := mm.mid
  set zmR := zm.mid
  have hmm_mem : Bmem mm mmR := Bmem_mid mm
  have hzm_mem : Bmem zm zmR := Bmem_mid zm
  have hmm_bds : maR ≤ mmR ∧ mmR ≤ mbR := hExM.1.midPt_bounds hExM.2 hm_box.1 hm_box.2
  have hzm_bds : zaR ≤ zmR ∧ zmR ≤ zbR := hExZ.1.midPt_bounds hExZ.2 hz_box.1 hz_box.2

  let hm := B.max (B.sub mb mm) (B.sub mm ma)
  let hz := B.max (B.sub zb zm) (B.sub zm za)
  set hmR := max (mbR - mmR) (mmR - maR)
  set hzR := max (zbR - zmR) (zmR - zaR)
  have hhm_mem : Bmem hm hmR :=
    Bmem_max (Bmem_sub hmb_mem hmm_mem) (Bmem_sub hmm_mem hma_mem)
  have hhz_mem : Bmem hz hzR :=
    Bmem_max (Bmem_sub hzb_mem hzm_mem) (Bmem_sub hzm_mem hza_mem)
  have hm_dist : |m - mmR| ≤ hmR := by
    rw [abs_le]
    exact ⟨by linarith [hm_box.1, le_max_right (mbR - mmR) (mmR - maR)],
           by linarith [hm_box.2, le_max_left (mbR - mmR) (mmR - maR)]⟩
  have hz_dist : |z - zmR| ≤ hzR := by
    rw [abs_le]
    exact ⟨by linarith [hz_box.1, le_max_right (zbR - zmR) (zmR - zaR)],
           by linarith [hz_box.2, le_max_left (zbR - zmR) (zmR - zaR)]⟩

  let p0Lo := B.sub ma (B.div zb B.two)
  let p0Hi := B.sub mb (B.div za B.two)
  let p1Lo := B.add ma (B.div za B.two)
  let p1Hi := B.add mb (B.div zb B.two)
  let wIv  := B.hull p0Lo p1Hi
  set p0LoR := maR - zbR / 2 with hp0LoR_def
  set p0HiR := mbR - zaR / 2 with hp0HiR_def
  set p1LoR := maR + zaR / 2 with hp1LoR_def
  set p1HiR := mbR + zbR / 2 with hp1HiR_def
  have hp0Lo_mem : Bmem p0Lo p0LoR := Bmem_sub hma_mem (Bmem_div hzb_mem Bmem_two)
  have hp0Hi_mem : Bmem p0Hi p0HiR := Bmem_sub hmb_mem (Bmem_div hza_mem Bmem_two)
  have hp1Lo_mem : Bmem p1Lo p1LoR := Bmem_add hma_mem (Bmem_div hza_mem Bmem_two)
  have hp1Hi_mem : Bmem p1Hi p1HiR := Bmem_add hmb_mem (Bmem_div hzb_mem Bmem_two)

  unfold checkReg4aLeaf at hEval
  change (if band (B.pos p0Lo) (band (B.lt p1Hi B.one) (band (B.pos zm) (B.pos dhB))) then _ else false) = true at hEval
  cases hGuard : band (B.pos p0Lo) (band (B.lt p1Hi B.one) (band (B.pos zm) (B.pos dhB))) with
  | false => rw [if_neg (by rw [hGuard]; decide)] at hEval; cases hEval
  | true =>
  rw [if_pos hGuard] at hEval
  obtain ⟨hp0Lo_posB, hG1⟩ := band_eq_true_iff.mp hGuard
  obtain ⟨hp1Hi_ltB, hG2⟩ := band_eq_true_iff.mp hG1
  obtain ⟨hzm_posB, hdh_posB⟩ := band_eq_true_iff.mp hG2

  have hp0Lo_pos : 0 < p0LoR := B.pos_sound hp0Lo_posB hp0Lo_mem
  have hp1Hi_lt  : p1HiR < 1 := B.lt_sound hp1Hi_ltB hp1Hi_mem Bmem_one
  have hzm_pos   : 0 < zmR   := B.pos_sound hzm_posB hzm_mem
  have hdh_pos   : 0 < dhR   := hD.dh_pos
  have hdh_half  : dhR < 1 / 2 := by linarith [hD.dh_le]
  have hzb_pos   : 0 < zbR   := lt_of_lt_of_le hz0 hz_box.2
  have hsum_z_pos : 0 < zaR + zbR := sum_pos_of_midPt_pos hExZ.1 hExZ.2 hzm_pos

  have hp0_order : p0LoR ≤ p0HiR ∧ p0HiR < p1HiR :=
    ⟨by linarith [hm_box.1, hm_box.2, hz_box.1, hz_box.2], by linarith⟩
  have hp1_order : p0LoR < p1LoR ∧ p1LoR ≤ p1HiR :=
    ⟨by linarith, by linarith [hm_box.1, hm_box.2, hz_box.1, hz_box.2]⟩
  have hw_mem : ∀ w, p0LoR ≤ w → w ≤ p1HiR → Bmem wIv w := fun w hw1 hw2 =>
    Bmem_hull hp0Lo_mem hp1Hi_mem ⟨(min_le_left _ _).trans hw1, hw2.trans (le_max_right _ _)⟩

  set p0 := m - z / 2 with hp0_def
  set p1 := m + z / 2 with hp1_def
  have hp0_in : p0LoR ≤ p0 ∧ p0 ≤ p0HiR := ⟨by linarith, by linarith⟩
  have hp1_in : p1LoR ≤ p1 ∧ p1 ≤ p1HiR := ⟨by linarith, by linarith⟩
  have hp01_lt : p0 < p1 := by linarith
  have hD_nn : 0 ≤ D_twoPt p0 p1 d :=
    D_twoPt_nonneg (by linarith) hp01_lt.le (by linarith) hd0.le (by linarith [hD.d_le_dh, hD.dh_le])

  cases hTag0 : (tag == 0) with
  | true =>
    rw [if_pos hTag0] at hEval
    -- `tag == 0`: 1st-order centered form on `Q(m', z')`
    obtain ⟨ds2, hds2_mem, hds2_nn, hds2_le⟩ := hD.mem_dOverS2
    let ds2LoB := dOverS2Arb dlB
    let p0m := B.sub mm (B.div zm B.two)
    let p1m := B.add mm (B.div zm B.two)
    let g0m := GArb p0m
    let g1m := GArb p1m
    let fzm := B.div (B.sub (B.sub (B.add (GArb (B.add p0m (B.mul dhB zm)))
      (GArb (B.sub p1m (B.mul dhB zm)))) g0m) g1m) (B.mul (B.mul B.two dhB) (B.sq zm))
    let spm := B.add (B.mul alB g1m) (B.mul (B.sub B.one alB) g0m)
    let shzm := B.div (B.sub (B.sub p1m (B.div g1m fourL)) (B.sub p0m (B.div g0m fourL))) zm
    let qm := B.sub (B.mul ds2LoB (B.mul fzm spm)) (B.mul muB (B.sq shzm))
    let tw := GTaylor4 wIv
    let gppIv := B.mul B.two tw.c2
    let g3Iv  := B.mul B.six tw.c3
    let b4Iv  := B.mul (B.ofInt 24) tw.c4
    let g4Abs := b4Iv.absMax
    let g3Abs := g3Iv.absMax
    let negGppHalf := B.div (B.neg gppIv) B.two
    let fzIv := B.hull (B.mul (B.sub B.one dhB) negGppHalf) negGppHalf
    let gpW  := GDerivSafe p0Lo p1Hi
    let shzIv := B.sub B.one (B.div gpW fourL)
    let spIv := B.add (B.mul alB (GValEncl p1Lo p1Hi))
      (B.mul (B.sub B.one alB) (GValEncl p0Lo p0Hi))
    let negG3Half := B.div (B.neg g3Iv) B.two
    let dFzDm := B.hull (B.mul (B.sub B.one dhB) negG3Half) negG3Half
    let dFzDzRad := B.mul (B.div zb (B.ofInt 24)) g4Abs
    let dFzDz := B.hull (B.neg dFzDzRad) dFzDzRad
    let dShzDm := B.div (B.neg gppIv) fourL
    let dShzDzRad := B.mul (B.div zb (B.mul (B.ofInt 48) cL)) g3Abs
    let dShzDz := B.hull (B.neg dShzDzRad) dShzDzRad
    let gp0 := GDerivSafe p0Lo p0Hi
    let gp1 := GDerivSafe p1Lo p1Hi
    let dSpDm := B.add (B.mul alB gp1) (B.mul (B.sub B.one alB) gp0)
    let dSpDz := B.div (B.sub (B.mul alB gp1) (B.mul (B.sub B.one alB) gp0)) B.two
    let dQDm := B.sub (B.mul ds2LoB (B.add (B.mul dFzDm spIv) (B.mul fzIv dSpDm)))
      (B.mul (B.mul B.two muB) (B.mul shzIv dShzDm))
    let dQDz := B.sub (B.mul ds2LoB (B.add (B.mul dFzDz spIv) (B.mul fzIv dSpDz)))
      (B.mul (B.mul B.two muB) (B.mul shzIv dShzDz))
    let rad := B.add (B.mul dQDm.absMax hm) (B.mul dQDz.absMax hz)

    change (if B.pos qm then B.pos (B.sub qm.lowerBall rad) else false) = true at hEval
    cases hQmPos : B.pos qm with
    | false => rw [if_neg (by rw [hQmPos]; decide)] at hEval; cases hEval
    | true =>
    rw [if_pos hQmPos] at hEval
    have hSubPos : B.pos (B.sub qm.lowerBall rad) = true := hEval
    clear hEval
    -- Extract `.ok = true` flags from `B.pos (B.sub qm.lowerBall rad) = true`
    have hSubOk : (B.sub qm.lowerBall rad).ok = true := B.pos_ok hSubPos
    obtain ⟨hqmLbOk, hradOk⟩ := B.sub_ok hSubOk
    have hqmOk : qm.ok = true := B.lowerBall_ok hqmLbOk
    obtain ⟨hcmOk, hczOk⟩ := B.add_ok hradOk
    have hdQDmOk : dQDm.ok = true := B.absMax_ok (B.mul_ok hcmOk).1
    have hdQDzOk : dQDz.ok = true := B.absMax_ok (B.mul_ok hczOk).1
    have hdFzDzOk : dFzDz.ok = true :=
      (B.mul_ok (B.add_ok (B.mul_ok (B.sub_ok hdQDzOk).1).2).1).1
    have hdFzDzRadOk : dFzDzRad.ok = true := (B.hull_ok hdFzDzOk).2
    have hb4Ok : b4Iv.ok = true := B.absMax_ok (B.mul_ok hdFzDzRadOk).2
    have hdShzDzOk : dShzDz.ok = true :=
      (B.mul_ok (B.mul_ok (B.sub_ok hdQDzOk).2).2).2
    have hdShzDzRadOk : dShzDzRad.ok = true := (B.hull_ok hdShzDzOk).2
    have hg3Ok : g3Iv.ok = true := B.absMax_ok (B.mul_ok hdShzDzRadOk).2

    -- Uniform bounds on `|G'''|` and `|G''''|` over `[p0LoR, p1HiR]`
    have hw_jet : ∀ w, p0LoR ≤ w → w ≤ p1HiR →
        HasJet4At G_kern (deriv G_kern) (deriv^[2] G_kern) (deriv^[3] G_kern) (deriv^[4] G_kern) w tw :=
      fun w hw1 hw2 => GTaylor4_sound (hw_mem w hw1 hw2) (by linarith) (by linarith)
    have hgpp_mem : ∀ w, p0LoR ≤ w → w ≤ p1HiR → Bmem gppIv (deriv (deriv G_kern) w) := by
      intro w hw1 hw2
      have eq : 2 * (deriv^[2] G_kern w / 2) = deriv (deriv G_kern) w := by
        simp [Function.iterate_succ_apply']; ring
      exact eq ▸ Bmem_mul Bmem_two (hw_jet w hw1 hw2).mem2
    have hg3_mem : ∀ w, p0LoR ≤ w → w ≤ p1HiR → Bmem g3Iv (deriv^[3] G_kern w) := by
      intro w hw1 hw2
      have eq : 6 * (deriv^[3] G_kern w / 6) = deriv^[3] G_kern w := by ring
      exact eq ▸ Bmem_mul Bmem_six (hw_jet w hw1 hw2).mem3
    have hb4_mem : ∀ w, p0LoR ≤ w → w ≤ p1HiR → Bmem b4Iv (deriv^[4] G_kern w) := by
      intro w hw1 hw2
      have eq : (24 : ℝ) * (deriv^[4] G_kern w / 24) = deriv^[4] G_kern w := by ring
      exact eq ▸ Bmem_mul (by simpa using Bmem_ofInt 24) (hw_jet w hw1 hw2).mem4

    obtain ⟨g3M, hg3M_mem, hg3M_spec⟩ := exists_absMax_bound hg3Ok
    obtain ⟨g4M, hg4M_mem, hg4M_spec⟩ := exists_absMax_bound hb4Ok
    have hg3Abs_nn : 0 ≤ g3M := (hg3M_spec _ (hg3_mem p0LoR le_rfl (by linarith))).1
    have hg4Abs_nn : 0 ≤ g4M := (hg4M_spec _ (hb4_mem p0LoR le_rfl (by linarith))).1
    have hg3_abs : ∀ w, p0LoR ≤ w → w ≤ p1HiR → |deriv^[3] G_kern w| ≤ g3M :=
      fun w hw1 hw2 => (hg3M_spec _ (hg3_mem w hw1 hw2)).2
    have hg4_abs : ∀ w, p0LoR ≤ w → w ≤ p1HiR → |deriv^[4] G_kern w| ≤ g4M :=
      fun w hw1 hw2 => (hg4M_spec _ (hb4_mem w hw1 hw2)).2

    -- Define the real centered-form functions `FzR, SpR, ShzR, QR` on `(m', z')`
    let FzR : ℝ → ℝ → ℝ := fun m' z' =>
      (G_kern ((m' - z' / 2) + dhR * z') + G_kern ((m' + z' / 2) - dhR * z') -
        G_kern (m' - z' / 2) - G_kern (m' + z' / 2)) / (2 * dhR * z' ^ 2)
    let SpR : ℝ → ℝ → ℝ := fun m' z' =>
      b.alR * G_kern (m' + z' / 2) + (1 - b.alR) * G_kern (m' - z' / 2)
    let ShzR : ℝ → ℝ → ℝ := fun m' z' =>
      (fSh_real (m' + z' / 2) - fSh_real (m' - z' / 2)) / z'
    let QR : ℝ → ℝ → ℝ := fun m' z' =>
      ds2 * (FzR m' z' * SpR m' z') - b.muR * (ShzR m' z') ^ 2

    -- Midpoint evaluation `Bmem qm (QR mmR zmR)`
    have hp0m_in : p0LoR ≤ mmR - zmR / 2 ∧ mmR - zmR / 2 ≤ p0HiR :=
      ⟨by linarith [hmm_bds.1, hzm_bds.2], by linarith [hmm_bds.2, hzm_bds.1]⟩
    have hp1m_in : p1LoR ≤ mmR + zmR / 2 ∧ mmR + zmR / 2 ≤ p1HiR :=
      ⟨by linarith [hmm_bds.1, hzm_bds.1], by linarith [hmm_bds.2, hzm_bds.2]⟩
    have hdhz_pos : 0 < dhR * zmR := mul_pos hdh_pos hzm_pos
    have hdhz_lt  : dhR * zmR < zmR := by
      have := mul_lt_mul_of_pos_right hdh_half hzm_pos
      linarith
    have hqm_mem : Bmem qm (QR mmR zmR) := by
      have hp0m_mem : Bmem p0m (mmR - zmR / 2) := Bmem_sub hmm_mem (Bmem_div hzm_mem Bmem_two)
      have hp1m_mem : Bmem p1m (mmR + zmR / 2) := Bmem_add hmm_mem (Bmem_div hzm_mem Bmem_two)
      have hg0m_mem : Bmem g0m (G_kern (mmR - zmR / 2)) :=
        Bmem_GArb hp0m_mem (by linarith) (by linarith)
      have hg1m_mem : Bmem g1m (G_kern (mmR + zmR / 2)) :=
        Bmem_GArb hp1m_mem (by linarith) (by linarith)
      have hq0d_mem : Bmem (GArb (B.add p0m (B.mul dhB zm)))
          (G_kern ((mmR - zmR / 2) + dhR * zmR)) :=
        Bmem_GArb (Bmem_add hp0m_mem (Bmem_mul hdh_mem hzm_mem))
          (by linarith) (by linarith)
      have hq1d_mem : Bmem (GArb (B.sub p1m (B.mul dhB zm)))
          (G_kern ((mmR + zmR / 2) - dhR * zmR)) :=
        Bmem_GArb (Bmem_sub hp1m_mem (Bmem_mul hdh_mem hzm_mem))
          (by linarith) (by linarith)
      have hfzm_mem : Bmem fzm (FzR mmR zmR) :=
        Bmem_div (Bmem_sub (Bmem_sub (Bmem_add hq0d_mem hq1d_mem) hg0m_mem) hg1m_mem)
          (Bmem_mul (Bmem_mul Bmem_two hdh_mem) (Bmem_sq hzm_mem))
      have hspm_mem : Bmem spm (SpR mmR zmR) :=
        Bmem_add (Bmem_mul hal_mem hg1m_mem) (Bmem_mul (Bmem_sub Bmem_one hal_mem) hg0m_mem)
      have hshzm_mem : Bmem shzm (ShzR mmR zmR) :=
        Bmem_div (Bmem_sub (Bmem_sub hp1m_mem (Bmem_div hg1m_mem Bmem_fourL))
          (Bmem_sub hp0m_mem (Bmem_div hg0m_mem Bmem_fourL))) hzm_mem
      exact Bmem_sub (Bmem_mul hds2_mem (Bmem_mul hfzm_mem hspm_mem))
        (Bmem_mul hmu_mem (Bmem_sq hshzm_mem))

    -- Common value enclosures of `FzR m' z'`, `SpR m' z'`, `ShzR m' z'` on the box (`z' > 0`)
    have hValEncl : ∀ m' z', maR ≤ m' → m' ≤ mbR → zaR ≤ z' → z' ≤ zbR → 0 < z' →
        Bmem fzIv (FzR m' z') ∧ Bmem spIv (SpR m' z') ∧ Bmem shzIv (ShzR m' z') := by
      intro m' z' hm1 hm2 hz1 hz2 hz_pos
      have hq0 : p0LoR ≤ m' - z' / 2 ∧ m' - z' / 2 ≤ p0HiR := ⟨by linarith, by linarith⟩
      have hq1 : p1LoR ≤ m' + z' / 2 ∧ m' + z' / 2 ≤ p1HiR := ⟨by linarith, by linarith⟩
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨ξ, hξ1, hξ2, hFz_eq⟩ := symm_diff_eq_deriv2 hz_pos hdh_pos hdh_half
          hq0.1 (hq1.2)
          (fun x hx1 hx2 => hasDerivAt_G_kern (by linarith) (by linarith))
          (fun x hx1 hx2 => hasDerivAt_G_d1 (by linarith) (by linarith))
        have harg1 : m' - (1 / 2 - dhR) * z' = (m' - z' / 2) + dhR * z' := by ring
        have harg2 : m' + (1 / 2 - dhR) * z' = (m' + z' / 2) - dhR * z' := by ring
        rw [harg1, harg2] at hFz_eq
        have hneg_mem : Bmem negGppHalf (-deriv (deriv G_kern) ξ / 2) :=
          Bmem_div (Bmem_neg (hgpp_mem ξ hξ1 hξ2)) Bmem_two
        have hlhs_mem : Bmem (B.mul (B.sub B.one dhB) negGppHalf) (FzR m' z') := by
          unfold FzR; rw [hFz_eq]
          exact Bmem_mul (Bmem_sub Bmem_one hdh_mem) hneg_mem
        exact Bmem_hull_left hlhs_mem fun hok => ⟨_, hneg_mem hok⟩
      · exact Bmem_add
          (Bmem_mul hal_mem (Bmem_GValEncl hp1Lo_mem hp1Hi_mem (by linarith) (by linarith) hq1))
          (Bmem_mul (Bmem_sub Bmem_one hal_mem)
            (Bmem_GValEncl hp0Lo_mem hp0Hi_mem (by linarith) (by linarith) hq0))
      · have hq_lt : m' - z' / 2 < m' + z' / 2 := by linarith
        have hG_cont : ContinuousOn G_kern (Set.Icc (m' - z' / 2) (m' + z' / 2)) := fun x hx =>
          (hasDerivAt_G_kern (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G_kern (deriv G_kern) hq_lt hG_cont
          (fun x hx => hasDerivAt_G_kern (by linarith [hx.1]) (by linarith [hx.2]))
        have hξ_in : p0LoR ≤ ξ ∧ ξ ≤ p1HiR := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        have hgp_mem : Bmem gpW (deriv G_kern ξ) := by
          rw [← G_deriv1_eq_deriv (by linarith)]
          exact Bmem_GDerivSafe hp0Lo_mem hp1Hi_mem (by linarith) hp1Hi_lt hξ_in
        have hlen : (m' + z' / 2) - (m' - z' / 2) = z' := by ring
        rw [hlen] at hslope
        have hShz_eq : ShzR m' z' = 1 - deriv G_kern ξ / (4 * cL_real) := by
          have hG_diff : G_kern (m' + z' / 2) - G_kern (m' - z' / 2) = deriv G_kern ξ * z' := by
            rw [hslope, div_mul_cancel₀ _ hz_pos.ne']
          have hnum : fSh_real (m' + z' / 2) - fSh_real (m' - z' / 2) =
              z' - (G_kern (m' + z' / 2) - G_kern (m' - z' / 2)) / (4 * cL_real) := by
            unfold fSh_real; ring
          dsimp only [ShzR]
          rw [hnum, hG_diff, div_eq_iff hz_pos.ne']
          ring
        rw [hShz_eq]
        exact Bmem_sub Bmem_one (Bmem_div hgp_mem Bmem_fourL)

    obtain ⟨dQDmM, hdQDmM_mem, hdQDmM_spec⟩ := exists_absMax_bound hdQDmOk
    obtain ⟨dQDzM, hdQDzM_mem, hdQDzM_spec⟩ := exists_absMax_bound hdQDzOk
    obtain ⟨qmLo, hqmLo_mem, hqmLo_le⟩ := exists_lbOf hqmOk

    -- Step 1: 1D MVT in `m'` from `mmR` to `m` at fixed `zmR`
    have hm_partial : ∀ m', maR ≤ m' → m' ≤ mbR →
        ∃ dQm : ℝ, HasDerivAt (fun x => QR x zmR) dQm m' ∧ |dQm| ≤ dQDmM := by
      intro m' hm1 hm2
      obtain ⟨hFz_v, hSp_v, hShz_v⟩ := hValEncl m' zmR hm1 hm2 hzm_bds.1 hzm_bds.2 hzm_pos
      have hq0 : p0LoR ≤ m' - zmR / 2 ∧ m' - zmR / 2 ≤ p0HiR :=
        ⟨by linarith [hzm_bds.2], by linarith [hzm_bds.1]⟩
      have hq1 : p1LoR ≤ m' + zmR / 2 ∧ m' + zmR / 2 ≤ p1HiR :=
        ⟨by linarith [hzm_bds.1], by linarith [hzm_bds.2]⟩
      -- `∂_m FzR`
      set dFz_m := (deriv G_kern ((m' - zmR / 2) + dhR * zmR) +
        deriv G_kern ((m' + zmR / 2) - dhR * zmR) -
        deriv G_kern (m' - zmR / 2) - deriv G_kern (m' + zmR / 2)) / (2 * dhR * zmR ^ 2)
      have hdFz_deriv : HasDerivAt (fun x => FzR x zmR) dFz_m m' := by
        have h1 : HasDerivAt (fun x => G_kern ((x - zmR / 2) + dhR * zmR))
            (deriv G_kern ((m' - zmR / 2) + dhR * zmR) * 1) m' :=
          (hasDerivAt_G_kern (by linarith) (by linarith)).comp m'
            (((hasDerivAt_id m').sub_const (zmR / 2)).add_const (dhR * zmR))
        have h2 : HasDerivAt (fun x => G_kern ((x + zmR / 2) - dhR * zmR))
            (deriv G_kern ((m' + zmR / 2) - dhR * zmR) * 1) m' :=
          (hasDerivAt_G_kern (by linarith) (by linarith)).comp m'
            (((hasDerivAt_id m').add_const (zmR / 2)).sub_const (dhR * zmR))
        have h3 : HasDerivAt (fun x => G_kern (x - zmR / 2)) (deriv G_kern (m' - zmR / 2) * 1) m' :=
          (hasDerivAt_G_kern (by linarith) (by linarith)).comp m'
            ((hasDerivAt_id m').sub_const (zmR / 2))
        have h4 : HasDerivAt (fun x => G_kern (x + zmR / 2)) (deriv G_kern (m' + zmR / 2) * 1) m' :=
          (hasDerivAt_G_kern (by linarith) (by linarith)).comp m'
            ((hasDerivAt_id m').add_const (zmR / 2))
        exact ((((h1.add h2).sub h3).sub h4).div_const (2 * dhR * zmR ^ 2)).congr_deriv
          (by unfold dFz_m; ring)
      have hdFz_mem : Bmem dFzDm dFz_m := by
        obtain ⟨ξ, hξ1, hξ2, heq⟩ := symm_diff_eq_deriv2
          (H := deriv G_kern) (H₁ := deriv (deriv G_kern)) (H₂ := deriv^[3] G_kern)
          hzm_pos hdh_pos hdh_half hq0.1 hq1.2
          (fun x hx1 hx2 => hasDerivAt_G_d1 (by linarith) (by linarith))
          (fun x hx1 hx2 => hasDerivAt_G_d2 (by linarith) (by linarith))
        have ha1 : m' - (1 / 2 - dhR) * zmR = (m' - zmR / 2) + dhR * zmR := by ring
        have ha2 : m' + (1 / 2 - dhR) * zmR = (m' + zmR / 2) - dhR * zmR := by ring
        rw [ha1, ha2] at heq
        have hneg_mem : Bmem negG3Half (-deriv^[3] G_kern ξ / 2) :=
          Bmem_div (Bmem_neg (hg3_mem ξ hξ1 hξ2)) Bmem_two
        have hlhs : Bmem (B.mul (B.sub B.one dhB) negG3Half) dFz_m := by
          unfold dFz_m; rw [heq]
          exact Bmem_mul (Bmem_sub Bmem_one hdh_mem) hneg_mem
        exact Bmem_hull_left hlhs fun hok => ⟨_, hneg_mem hok⟩
      -- `∂_m SpR`
      set dSp_m := b.alR * deriv G_kern (m' + zmR / 2) + (1 - b.alR) * deriv G_kern (m' - zmR / 2)
      have hdSp_deriv : HasDerivAt (fun x => SpR x zmR) dSp_m m' := by
        have h1 : HasDerivAt (fun x => G_kern (x + zmR / 2)) (deriv G_kern (m' + zmR / 2) * 1) m' :=
          (hasDerivAt_G_kern (by linarith) (by linarith)).comp m' ((hasDerivAt_id m').add_const _)
        have h0 : HasDerivAt (fun x => G_kern (x - zmR / 2)) (deriv G_kern (m' - zmR / 2) * 1) m' :=
          (hasDerivAt_G_kern (by linarith) (by linarith)).comp m' ((hasDerivAt_id m').sub_const _)
        exact ((h1.const_mul b.alR).add (h0.const_mul (1 - b.alR))).congr_deriv
          (by unfold dSp_m; ring)
      have hgp0_v : Bmem gp0 (deriv G_kern (m' - zmR / 2)) := by
        rw [← G_deriv1_eq_deriv (by linarith)]
        exact Bmem_GDerivSafe hp0Lo_mem hp0Hi_mem (by linarith) (by linarith) hq0
      have hgp1_v : Bmem gp1 (deriv G_kern (m' + zmR / 2)) := by
        rw [← G_deriv1_eq_deriv (by linarith)]
        exact Bmem_GDerivSafe hp1Lo_mem hp1Hi_mem (by linarith) hp1Hi_lt hq1
      have hdSp_mem : Bmem dSpDm dSp_m :=
        Bmem_add (Bmem_mul hal_mem hgp1_v) (Bmem_mul (Bmem_sub Bmem_one hal_mem) hgp0_v)
      -- `∂_m ShzR`
      set dShz_m := -(deriv G_kern (m' + zmR / 2) - deriv G_kern (m' - zmR / 2)) / (4 * cL_real * zmR)
      have hdShz_deriv : HasDerivAt (fun x => ShzR x zmR) dShz_m m' := by
        have h1 : HasDerivAt (fun x => G_kern (x + zmR / 2)) (deriv G_kern (m' + zmR / 2) * 1) m' :=
          (hasDerivAt_G_kern (by linarith) (by linarith)).comp m' ((hasDerivAt_id m').add_const _)
        have h0 : HasDerivAt (fun x => G_kern (x - zmR / 2)) (deriv G_kern (m' - zmR / 2) * 1) m' :=
          (hasDerivAt_G_kern (by linarith) (by linarith)).comp m' ((hasDerivAt_id m').sub_const _)
        have hf1 : HasDerivAt (fun x => fSh_real (x + zmR / 2))
            (1 - deriv G_kern (m' + zmR / 2) * 1 / (4 * cL_real)) m' :=
          ((hasDerivAt_id m').add_const (zmR / 2)).sub (h1.div_const (4 * cL_real))
        have hf0 : HasDerivAt (fun x => fSh_real (x - zmR / 2))
            (1 - deriv G_kern (m' - zmR / 2) * 1 / (4 * cL_real)) m' :=
          ((hasDerivAt_id m').sub_const (zmR / 2)).sub (h0.div_const (4 * cL_real))
        exact ((hf1.sub hf0).div_const zmR).congr_deriv
          (by unfold dShz_m; field_simp [hzm_pos.ne', h4cL_pos.ne']; ring)
      have hdShz_mem : Bmem dShzDm dShz_m := by
        have hq_lt : m' - zmR / 2 < m' + zmR / 2 := by linarith
        have hGp_cont : ContinuousOn (deriv G_kern) (Set.Icc (m' - zmR / 2) (m' + zmR / 2)) :=
          fun x hx => (hasDerivAt_G_d1 (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (deriv G_kern) (deriv (deriv G_kern))
          hq_lt hGp_cont (fun x hx => hasDerivAt_G_d1 (by linarith [hx.1]) (by linarith [hx.2]))
        have hlen : (m' + zmR / 2) - (m' - zmR / 2) = zmR := by ring
        rw [hlen] at hslope
        have heq : dShz_m = -deriv (deriv G_kern) ξ / (4 * cL_real) := by
          unfold dShz_m
          have hdiff : deriv G_kern (m' + zmR / 2) - deriv G_kern (m' - zmR / 2) =
              deriv (deriv G_kern) ξ * zmR := by rw [hslope, div_mul_cancel₀ _ hzm_pos.ne']
          rw [hdiff]; field_simp [hzm_pos.ne', h4cL_pos.ne']
        rw [heq]
        exact Bmem_div (Bmem_neg (hgpp_mem ξ (by linarith [hξ.1]) (by linarith [hξ.2]))) Bmem_fourL
      -- Assemble `∂_m QR`
      set dQm := ds2 * (dFz_m * SpR m' zmR + FzR m' zmR * dSp_m) -
        2 * b.muR * (ShzR m' zmR * dShz_m)
      refine ⟨dQm, ?_, ?_⟩
      · have hprod := (hdFz_deriv.mul hdSp_deriv).const_mul ds2
        have hsq : HasDerivAt (fun x => (ShzR x zmR) ^ 2) (2 * ShzR m' zmR ^ (2 - 1) * dShz_m) m' :=
          hdShz_deriv.pow 2
        exact (hprod.sub (hsq.const_mul b.muR)).congr_deriv
          (by simp only [Nat.reduceSub, pow_one]; unfold dQm; ring)
      · have hdQm_mem : Bmem dQDm dQm :=
          Bmem_sub (Bmem_mul hds2_mem (Bmem_add (Bmem_mul hdFz_mem hSp_v) (Bmem_mul hFz_v hdSp_mem)))
            (Bmem_mul (Bmem_mul Bmem_two hmu_mem) (Bmem_mul hShz_v hdShz_mem))
        exact (hdQDmM_spec _ hdQm_mem).2

    -- Step 2: 1D MVT in `z'` from `zmR` to `z` at fixed `m`
    set zMin := min z zmR
    have hzMin_pos : 0 < zMin := lt_min hz0 hzm_pos
    have hz_partial : ∀ z', zMin ≤ z' → z' ≤ zbR →
        ∃ dQz : ℝ, HasDerivAt (fun w => QR m w) dQz z' ∧ |dQz| ≤ dQDzM := by
      intro z' hz1 hz2
      have hz'_pos : 0 < z' := lt_of_lt_of_le hzMin_pos hz1
      have hza_le : zaR ≤ z' := (le_min hz_box.1 hzm_bds.1).trans hz1
      obtain ⟨hFz_v, hSp_v, hShz_v⟩ := hValEncl m z' hm_box.1 hm_box.2 hza_le hz2 hz'_pos
      have hq0 : p0LoR ≤ m - z' / 2 ∧ m - z' / 2 ≤ p0HiR :=
        ⟨by linarith [hm_box.1], by linarith [hm_box.2]⟩
      have hq1 : p1LoR ≤ m + z' / 2 ∧ m + z' / 2 ≤ p1HiR :=
        ⟨by linarith [hm_box.1], by linarith [hm_box.2]⟩
      -- `∂_z FzR`
      obtain ⟨dFz_z, hdFz_deriv', hdFz_abs⟩ := symm_diff_z_deriv_bound
        (H := G_kern) (H₁ := deriv G_kern) (H₂ := deriv (deriv G_kern))
        (H₃ := deriv^[3] G_kern) (H₄ := deriv^[4] G_kern)
        (a := p0LoR) (b := p1HiR) (m := m) (z := z') (dh := dhR) (M := g4M)
        hz'_pos hdh_pos hdh_half hg4Abs_nn hq0.1 hq1.2
        (fun x hx1 hx2 => hasDerivAt_G_kern (by linarith) (by linarith))
        (fun x hx1 hx2 => hasDerivAt_G_d1 (by linarith) (by linarith))
        (fun x hx1 hx2 => hasDerivAt_G_d2 (by linarith) (by linarith))
        (fun x hx1 hx2 => ⟨hasDerivAt_G_d3 (by linarith) (by linarith), hg4_abs x hx1 hx2⟩)
      have hdFz_deriv : HasDerivAt (fun w => FzR m w) dFz_z z' := by
        refine hdFz_deriv'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
        dsimp only [FzR]
        have h1 : (m - w / 2) + dhR * w = m - (1 / 2 - dhR) * w := by ring
        have h2 : (m + w / 2) - dhR * w = m + (1 / 2 - dhR) * w := by ring
        rw [h1, h2]
      have hdFz_rad_mem : Bmem dFzDzRad ((zbR / 24) * g4M) :=
        Bmem_mul (Bmem_div hzb_mem (by simpa using Bmem_ofInt 24)) hg4M_mem
      have hdFz_le : |dFz_z| ≤ (zbR / 24) * g4M :=
        hdFz_abs.trans (mul_le_mul_of_nonneg_right (by linarith) hg4Abs_nn)
      have hdFz_mem : Bmem dFzDz dFz_z := by
        have hrad_nn : 0 ≤ (zbR / 24) * g4M := by positivity
        exact Bmem_hull (Bmem_neg hdFz_rad_mem) hdFz_rad_mem
          ⟨by rw [min_eq_left (by linarith)]; exact (abs_le.mp hdFz_le).1,
           by rw [max_eq_right (by linarith)]; exact (abs_le.mp hdFz_le).2⟩
      have hi_add : HasDerivAt (fun w => m + w / 2) (1 / 2) z' :=
        ((hasDerivAt_const z' m).add ((hasDerivAt_id z').div_const 2)).congr_deriv (by ring)
      have hi_sub : HasDerivAt (fun w => m - w / 2) (-1 / 2) z' :=
        ((hasDerivAt_const z' m).sub ((hasDerivAt_id z').div_const 2)).congr_deriv (by ring)
      have hG_add : HasDerivAt (fun w => G_kern (m + w / 2)) (deriv G_kern (m + z' / 2) * (1 / 2)) z' :=
        (hasDerivAt_G_kern (by linarith) (by linarith)).comp z' hi_add
      have hG_sub : HasDerivAt (fun w => G_kern (m - w / 2)) (deriv G_kern (m - z' / 2) * (-1 / 2)) z' :=
        (hasDerivAt_G_kern (by linarith) (by linarith)).comp z' hi_sub
      -- `∂_z SpR`
      set dSp_z := (b.alR * deriv G_kern (m + z' / 2) - (1 - b.alR) * deriv G_kern (m - z' / 2)) / 2
      have hdSp_deriv : HasDerivAt (fun w => SpR m w) dSp_z z' :=
        ((hG_add.const_mul b.alR).add (hG_sub.const_mul (1 - b.alR))).congr_deriv
          (by unfold dSp_z; ring)
      have hgp0_v : Bmem gp0 (deriv G_kern (m - z' / 2)) := by
        rw [← G_deriv1_eq_deriv (by linarith)]
        exact Bmem_GDerivSafe hp0Lo_mem hp0Hi_mem (by linarith) (by linarith) hq0
      have hgp1_v : Bmem gp1 (deriv G_kern (m + z' / 2)) := by
        rw [← G_deriv1_eq_deriv (by linarith)]
        exact Bmem_GDerivSafe hp1Lo_mem hp1Hi_mem (by linarith) hp1Hi_lt hq1
      have hdSp_mem : Bmem dSpDz dSp_z :=
        Bmem_div (Bmem_sub (Bmem_mul hal_mem hgp1_v) (Bmem_mul (Bmem_sub Bmem_one hal_mem) hgp0_v)) Bmem_two
      -- `∂_z ShzR`
      set rem := (z' / 2) * (deriv G_kern (m + z' / 2) + deriv G_kern (m - z' / 2)) -
        (G_kern (m + z' / 2) - G_kern (m - z' / 2))
      set dShz_z := -rem / (4 * cL_real * z' ^ 2)
      have hdShz_deriv : HasDerivAt (fun w => ShzR m w) dShz_z z' := by
        have hf1 : HasDerivAt (fun w => fSh_real (m + w / 2))
            (1 / 2 - deriv G_kern (m + z' / 2) * (1 / 2) / (4 * cL_real)) z' :=
          hi_add.sub (hG_add.div_const (4 * cL_real))
        have hf0 : HasDerivAt (fun w => fSh_real (m - w / 2))
            (-1 / 2 - deriv G_kern (m - z' / 2) * (-1 / 2) / (4 * cL_real)) z' :=
          hi_sub.sub (hG_sub.div_const (4 * cL_real))
        exact ((hf1.sub hf0).div (hasDerivAt_id z') hz'_pos.ne').congr_deriv (by
          simp only [Pi.sub_apply, id_eq]
          unfold dShz_z rem fSh_real
          field_simp [hz'_pos.ne', h4cL_pos.ne']
          ring)
      have hrem_bnd := symm_chord_rem_bound
        (H := G_kern) (H₁ := deriv G_kern) (H₂ := deriv (deriv G_kern)) (H₃ := deriv^[3] G_kern)
        (a := p0LoR) (b := p1HiR) (m := m) (h := z' / 2) (M := g3M)
        (by positivity) hg3Abs_nn hq0.1 hq1.2
        (fun x hx1 hx2 => hasDerivAt_G_kern (by linarith) (by linarith))
        (fun x hx1 hx2 => hasDerivAt_G_d1 (by linarith) (by linarith))
        (fun x hx1 hx2 => ⟨hasDerivAt_G_d2 (by linarith) (by linarith), hg3_abs x hx1 hx2⟩)
      have hdShz_le : |dShz_z| ≤ (zbR / (48 * cL_real)) * g3M := by
        unfold dShz_z
        rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 4 * cL_real * z' ^ 2)]
        rw [div_le_iff₀ (by positivity : 0 < 4 * cL_real * z' ^ 2)]
        have h1 : (2 / 3) * g3M * (z' / 2) ^ 3 ≤
            (zbR / (48 * cL_real)) * g3M * (4 * cL_real * z' ^ 2) := by
          have eq : (zbR / (48 * cL_real)) * g3M * (4 * cL_real * z' ^ 2) -
              (2 / 3) * g3M * (z' / 2) ^ 3 =
              (zbR - z') * g3M * z' ^ 2 / 12 := by
            field_simp [hcL_pos.ne']; ring
          linarith [show 0 ≤ (zbR - z') * g3M * z' ^ 2 / 12 by
            exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hg3Abs_nn) (sq_nonneg z')) (by norm_num)]
        exact hrem_bnd.trans h1
      have hdShz_rad_mem : Bmem dShzDzRad ((zbR / (48 * cL_real)) * g3M) :=
        Bmem_mul (Bmem_div hzb_mem (Bmem_mul (by simpa using Bmem_ofInt 48) Bmem_cL))
          hg3M_mem
      have hdShz_mem : Bmem dShzDz dShz_z := by
        have hrad_nn : 0 ≤ (zbR / (48 * cL_real)) * g3M := by positivity
        exact Bmem_hull (Bmem_neg hdShz_rad_mem) hdShz_rad_mem
          ⟨by rw [min_eq_left (by linarith)]; exact (abs_le.mp hdShz_le).1,
           by rw [max_eq_right (by linarith)]; exact (abs_le.mp hdShz_le).2⟩
      -- Assemble `∂_z QR`
      set dQz := ds2 * (dFz_z * SpR m z' + FzR m z' * dSp_z) -
        2 * b.muR * (ShzR m z' * dShz_z)
      refine ⟨dQz, ?_, ?_⟩
      · have hprod := (hdFz_deriv.mul hdSp_deriv).const_mul ds2
        have hsq : HasDerivAt (fun w => (ShzR m w) ^ 2) (2 * ShzR m z' ^ (2 - 1) * dShz_z) z' :=
          hdShz_deriv.pow 2
        exact (hprod.sub (hsq.const_mul b.muR)).congr_deriv
          (by simp only [Nat.reduceSub, pow_one]; unfold dQz; ring)
      · have hdQz_mem : Bmem dQDz dQz :=
          Bmem_sub (Bmem_mul hds2_mem (Bmem_add (Bmem_mul hdFz_mem hSp_v) (Bmem_mul hFz_v hdSp_mem)))
            (Bmem_mul (Bmem_mul Bmem_two hmu_mem) (Bmem_mul hShz_v hdShz_mem))
        exact (hdQDzM_spec _ hdQz_mem).2

    -- Combine both 1D MVT steps with `B.pos (B.sub qm.lowerBall rad) = true`
    have hdQDm_nn : 0 ≤ dQDmM := by
      obtain ⟨_, _, hbnd⟩ := hm_partial mmR hmm_bds.1 hmm_bds.2
      exact (abs_nonneg _).trans hbnd
    have hdQDz_nn : 0 ≤ dQDzM := by
      obtain ⟨_, _, hbnd⟩ := hz_partial zmR (min_le_right _ _) hzm_bds.2
      exact (abs_nonneg _).trans hbnd
    have hstep_m : |QR m zmR - QR mmR zmR| ≤ dQDmM * hmR :=
      (abs_sub_le_of_exists_hasDerivAt_Icc hmm_bds hm_box hdQDm_nn hm_partial).trans
        (mul_le_mul_of_nonneg_left hm_dist hdQDm_nn)
    have hstep_z : |QR m z - QR m zmR| ≤ dQDzM * hzR :=
      (abs_sub_le_of_exists_hasDerivAt_Icc
        ⟨min_le_right _ _, hzm_bds.2⟩ ⟨min_le_left _ _, hz_box.2⟩
        hdQDz_nn hz_partial).trans (mul_le_mul_of_nonneg_left hz_dist hdQDz_nn)

    have hqm_lb : qmLo ≤ QR mmR zmR := hqmLo_le _ hqm_mem
    have hrad_mem : Bmem rad (dQDmM * hmR + dQDzM * hzR) :=
      Bmem_add (Bmem_mul hdQDmM_mem hhm_mem)
        (Bmem_mul hdQDzM_mem hhz_mem)
    have hQ_pos : 0 < QR m z := by
      have hpos := B.pos_sound hSubPos (Bmem_sub hqmLo_mem hrad_mem)
      have htri : QR mmR zmR - QR m z ≤ |QR m zmR - QR mmR zmR| + |QR m z - QR m zmR| := by
        linarith [neg_abs_le (QR m zmR - QR mmR zmR), neg_abs_le (QR m z - QR m zmR)]
      linarith

    -- Deduce `TwoPtIneq` from `0 < QR m z`
    refine ⟨hD_nn, ?_⟩
    have hFz_eq_D : FzR m z = D_twoPt p0 p1 dhR / (dhR * z ^ 2) := by
      dsimp only [FzR, p0, p1]
      unfold D_twoPt
      have e1 : (m + z / 2) - (m - z / 2) = z := by ring
      rw [e1, div_div, mul_assoc]
    have hFz_nn : 0 ≤ FzR m z := by
      rw [hFz_eq_D]
      exact div_nonneg (D_twoPt_nonneg (by linarith) hp01_lt.le (by linarith) hdh_pos.le (by linarith))
        (by positivity)
    have hFz_le : FzR m z ≤ D_twoPt p0 p1 d / (d * z ^ 2) := by
      rw [hFz_eq_D]
      have hanti := D_twoPt_div_d_anti_one (by linarith) hp01_lt.le (by linarith)
        hd0 hD.d_le_dh (by linarith)
      have hdiv := div_le_div_of_nonneg_right hanti (sq_nonneg z)
      simpa [div_div] using hdiv
    have hSp_eq : SpR m z = Spair_twoPt b.alR p0 p1 := rfl
    have hSp_nn : 0 ≤ Spair_twoPt b.alR p0 p1 := by
      unfold Spair_twoPt
      have hg0 := G_kern_nonneg (p := p0) (by linarith) (by linarith)
      have hg1 := G_kern_nonneg (p := p1) (by linarith) (by linarith)
      positivity
    have hShz_eq : ShzR m z = sh_twoPt p0 p1 / z := rfl
    have hprod_le : ds2 * (FzR m z * SpR m z) ≤
        (d / (s_real d) ^ 2) * ((D_twoPt p0 p1 d / (d * z ^ 2)) * Spair_twoPt b.alR p0 p1) := by
      rw [hSp_eq]
      exact mul_le_mul hds2_le (mul_le_mul_of_nonneg_right hFz_le hSp_nn)
        (mul_nonneg hFz_nn hSp_nn) (by positivity)
    have hlt_main : b.muR * (sh_twoPt p0 p1 / z) ^ 2 <
        (d / (s_real d) ^ 2) * ((D_twoPt p0 p1 d / (d * z ^ 2)) * Spair_twoPt b.alR p0 p1) := by
      unfold QR at hQ_pos
      rw [hShz_eq] at hQ_pos
      linarith
    have hsz_pos : 0 < (s_real d) ^ 2 * z ^ 2 := by positivity
    have hmul := (mul_lt_mul_of_pos_right hlt_main hsz_pos).le
    have hlhs : b.muR * (sh_twoPt p0 p1 / z) ^ 2 * ((s_real d) ^ 2 * z ^ 2) =
        b.muR * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 := by
      field_simp [hz0.ne']
    have hrhs : (d / (s_real d) ^ 2) *
        ((D_twoPt p0 p1 d / (d * z ^ 2)) * Spair_twoPt b.alR p0 p1) * ((s_real d) ^ 2 * z ^ 2) =
        D_twoPt p0 p1 d * Spair_twoPt b.alR p0 p1 := by
      field_simp [hs_pos.ne', hd0.ne', hz0.ne']
    rw [hlhs, hrhs] at hmul
    have hextra : 0 ≤ D_twoPt p0 p1 d * (b.lamR * D_twoPt p0 p1 d) := by positivity
    linarith [show D_twoPt p0 p1 d * (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) =
      D_twoPt p0 p1 d * Spair_twoPt b.alR p0 p1 + D_twoPt p0 p1 d * (b.lamR * D_twoPt p0 p1 d) by ring]

  | false =>
    rw [if_neg (by rw [hTag0]; decide)] at hEval
    cases hTag1 : (tag == 1) with
    | false => rw [if_neg (by rw [hTag1]; decide)] at hEval; cases hEval
    | true =>
    rw [if_pos hTag1] at hEval
    -- `tag == 1`: 0th-order fallback
    obtain ⟨kode, hkode_mem, hkode_nn, hkode_le⟩ := hD.mem_KOde
    let m20 :=
      if B.le p1Hi (B.ofRat 1 16) then
        let twS := B.hull (B.sqrt p0Lo) (B.sqrt p1Hi)
        let (pj0, pj1, pj2) := psiJet twS
        let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
          (B.mul (B.sq twS) pj2)) B.four
        B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))
      else
        B.div (B.neg (GJet wIv).2.2).lowerBall B.two
    let sh0 := B.sub B.one (B.div (GDerivPt p1Hi).lowerBall fourL)
    let gWLo := (GValEncl p0Lo p1Hi).lowerBall
    let lb0 := B.div (B.mul (B.div (KOdeArb dlB) B.four) (B.mul m20 gWLo)) (B.sq sh0)
    change band (B.pos m20) (band (B.pos sh0) (band (B.pos gWLo) (B.lt muB lb0))) = true at hEval
    obtain ⟨hm20_posB, hE1⟩ := band_eq_true_iff.mp hEval
    obtain ⟨hsh0_posB, hE2⟩ := band_eq_true_iff.mp hE1
    obtain ⟨hgW_posB, hmu_ltB⟩ := band_eq_true_iff.mp hE2
    clear hEval

    -- 1. `m20` encloses a positive uniform lower bound on `-G''(w) / 2` over `w ∈ [p0LoR, p1HiR]`
    have hm20_sound : ∃ m20R : ℝ, Bmem m20 m20R ∧ 0 < m20R ∧
        ∀ w, p0LoR ≤ w → w ≤ p1HiR → m20R ≤ -deriv (deriv G_kern) w / 2 := by
      have hm20_eq : m20 =
          if B.le p1Hi (B.ofRat 1 16) then
            let twS := B.hull (B.sqrt p0Lo) (B.sqrt p1Hi)
            let (pj0, pj1, pj2) := psiJet twS
            let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
              (B.mul (B.sq twS) pj2)) B.four
            B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))
          else
            B.div (B.neg (GJet wIv).2.2).lowerBall B.two := rfl
      cases h16 : B.le p1Hi (B.ofRat 1 16) with
      | true =>
        rw [hm20_eq, if_pos h16] at hm20_posB ⊢
        have hp1Hi_le16 : p1HiR ≤ 1 / 16 :=
          B.le_sound h16 hp1Hi_mem (by simpa using Bmem_ofRat 1 16)
        let twS := B.hull (B.sqrt p0Lo) (B.sqrt p1Hi)
        change B.pos (m20Corner twS p1Hi) = true at hm20_posB
        change ∃ m20R : ℝ, Bmem (m20Corner twS p1Hi) m20R ∧ 0 < m20R ∧
          ∀ w, p0LoR ≤ w → w ≤ p1HiR → m20R ≤ -deriv (deriv G_kern) w / 2
        obtain ⟨pj0, pj1, pj2, hPj⟩ := exists_triple (psiJet twS)
        rw [m20Corner_eq twS p1Hi pj0 pj1 pj2 hPj] at hm20_posB ⊢
        let w0d := B.div (B.add (B.add (B.mul B.three pj0) (B.mul (B.mul B.five twS) pj1))
          (B.mul (B.sq twS) pj2)) B.four
        have hm20Ok : (B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))).ok = true := B.pos_ok hm20_posB
        have hw0dOk : w0d.ok = true := B.lowerBall_ok (B.div_ok hm20Ok).1
        obtain ⟨w0dLo, hw0dLo_mem, hw0dLo_le⟩ := exists_lbOf hw0dOk
        let m20R := w0dLo / (2 * Real.sqrt p1HiR)
        have hm20_mem : Bmem (B.div w0d.lowerBall (B.mul B.two (B.sqrt p1Hi))) m20R :=
          Bmem_div hw0dLo_mem (Bmem_mul Bmem_two (Bmem_sqrt hp1Hi_mem))
        have hm20_pos : 0 < m20R := B.pos_sound hm20_posB hm20_mem
        have hsqHi_pos : 0 < Real.sqrt p1HiR := Real.sqrt_pos.mpr (by linarith)
        have hw0d_pos : 0 < w0dLo := by
          have := mul_pos hm20_pos (show 0 < 2 * Real.sqrt p1HiR by positivity)
          rwa [div_mul_cancel₀ _ (by positivity)] at this
        refine ⟨m20R, hm20_mem, hm20_pos, fun w hw1 hw2 => ?_⟩
        set t := Real.sqrt w
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
        have ht_lo : Real.sqrt p0LoR ≤ t := Real.sqrt_le_sqrt hw1
        have ht_hi : t ≤ Real.sqrt p1HiR := Real.sqrt_le_sqrt hw2
        have ht_max : t ≤ 3 / 4 := by
          have : Real.sqrt p1HiR ≤ 1 / 4 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
            exact Real.sqrt_le_sqrt (by linarith)
          linarith
        have htwS_mem : Bmem twS t :=
          Bmem_hull (Bmem_sqrt hp0Lo_mem) (Bmem_sqrt hp1Hi_mem)
            ⟨(min_le_left _ _).trans ht_lo, ht_hi.trans (le_max_right _ _)⟩
        have hpj := psiJet_sound htwS_mem ht_pos.le ht_max
        rw [hPj] at hpj
        obtain ⟨hpj0, hpj1, hpj2⟩ := hpj
        have hw0d_mem : Bmem w0d (w0_kern t) := by
          unfold w0_kern
          exact Bmem_div (Bmem_add (Bmem_add (Bmem_mul Bmem_three hpj0)
            (Bmem_mul (Bmem_mul Bmem_five htwS_mem) hpj1))
            (Bmem_mul (Bmem_sq htwS_mem) hpj2)) Bmem_four
        have hw0_lb : w0dLo ≤ w0_kern t := hw0dLo_le _ hw0d_mem
        have htsq : t ^ 2 = w := Real.sq_sqrt (by linarith)
        have hcorner := (G_deriv_corner_zero ht_pos ht_max).2.1
        rw [htsq] at hcorner
        have hneg_eq : -deriv (deriv G_kern) w / 2 = w0_kern t / (2 * t) := by
          rw [hcorner]; ring
        rw [hneg_eq]
        dsimp only [m20R]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact mul_le_mul hw0_lb (by linarith) (by positivity) (hw0d_pos.le.trans hw0_lb)
      | false =>
        have h16' : ¬ (B.le p1Hi (B.ofRat 1 16) = true) := by rw [h16]; decide
        rw [hm20_eq, if_neg h16'] at hm20_posB ⊢
        let negGpp := B.neg (GJet wIv).2.2
        have hm20Ok : (B.div negGpp.lowerBall B.two).ok = true := B.pos_ok hm20_posB
        have hnegOk : negGpp.ok = true := B.lowerBall_ok (B.div_ok hm20Ok).1
        obtain ⟨negLo, hnegLo_mem, hnegLo_le⟩ := exists_lbOf hnegOk
        let m20R := negLo / 2
        have hm20_mem : Bmem (B.div negGpp.lowerBall B.two) m20R :=
          Bmem_div hnegLo_mem Bmem_two
        have hm20_pos : 0 < m20R := B.pos_sound hm20_posB hm20_mem
        refine ⟨m20R, hm20_mem, hm20_pos, fun w hw1 hw2 => ?_⟩
        have hmem_w : Bmem negGpp (-deriv (deriv G_kern) w) :=
          Bmem_neg (Bmem_GJet_d2 (hw_mem w hw1 hw2) (by linarith) (by linarith))
        have hlb := hnegLo_le _ hmem_w
        dsimp only [m20R]; linarith

    obtain ⟨m20R, hm20_mem, hm20_pos, hm20_bnd⟩ := hm20_sound

    -- 2. Apply `symm_diff_eq_deriv2` at `(m, z, d)` to bound `D_twoPt p0 p1 d` from below
    have hD_lb : d * (1 - d) * z ^ 2 * m20R ≤ D_twoPt p0 p1 d := by
      obtain ⟨ξ, hξ1, hξ2, heq⟩ := symm_diff_eq_deriv2 hz0 hd0 (by linarith [hD.d_le_dh, hD.dh_le])
        hp0_in.1 hp1_in.2
        (fun x hx1 hx2 => hasDerivAt_G_kern (by linarith) (by linarith))
        (fun x hx1 hx2 => hasDerivAt_G_d1 (by linarith) (by linarith))
      have ha1 : m - (1 / 2 - d) * z = p0 + d * (p1 - p0) := by unfold p0 p1; ring
      have ha2 : m + (1 / 2 - d) * z = p1 - d * (p1 - p0) := by unfold p0 p1; ring
      rw [ha1, ha2] at heq
      have hD_eq : D_twoPt p0 p1 d = d * (1 - d) * z ^ 2 * (-deriv (deriv G_kern) ξ / 2) := by
        have hdz_ne : (2 * d * z ^ 2 : ℝ) ≠ 0 := by positivity
        rw [div_eq_iff hdz_ne] at heq
        unfold D_twoPt
        change (G_kern (p0 + d * (p1 - p0)) + G_kern (p1 - d * (p1 - p0)) -
          G_kern (m - z / 2) - G_kern (m + z / 2)) / 2 = _
        linarith
      rw [hD_eq]
      exact mul_le_mul_of_nonneg_left (hm20_bnd ξ hξ1 hξ2)
        (mul_nonneg (mul_nonneg hd0.le (by linarith [hD.d_le_dh, hD.dh_le])) (sq_nonneg z))

    -- 3. `sh0` bounds `sh_twoPt p0 p1 / z` from above
    have hgpHi_ok : (GDerivPt p1Hi).ok = true :=
      B.lowerBall_ok (B.div_ok (B.sub_ok (B.pos_ok hsh0_posB)).2).1
    obtain ⟨gpHiLo, hgpHiLo_mem, hgpHiLo_le⟩ := exists_lbOf hgpHi_ok
    set sh0R := 1 - gpHiLo / (4 * cL_real) with hsh0R_def
    have hsh0_mem : Bmem sh0 sh0R :=
      Bmem_sub Bmem_one (Bmem_div hgpHiLo_mem Bmem_fourL)
    have hsh0_pos : 0 < sh0R := B.pos_sound hsh0_posB hsh0_mem
    have hsh_div_le : 0 ≤ sh_twoPt p0 p1 / z ∧ sh_twoPt p0 p1 / z ≤ sh0R := by
      have hfSh_mono := fSh_real_strictMonoOn (a := p0) (b := p1)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hp01_lt
      have hsh_nn : 0 ≤ sh_twoPt p0 p1 / z := div_nonneg (by unfold sh_twoPt; linarith) hz0.le
      refine ⟨hsh_nn, ?_⟩
      have hG_cont : ContinuousOn G_kern (Set.Icc p0 p1) := fun x hx =>
        (hasDerivAt_G_kern (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope G_kern (deriv G_kern) hp01_lt hG_cont
        (fun x hx => hasDerivAt_G_kern (by linarith [hx.1]) (by linarith [hx.2]))
      have hlen : p1 - p0 = z := by unfold p0 p1; ring
      rw [hlen] at hslope
      have hsh_eq : sh_twoPt p0 p1 / z = 1 - deriv G_kern ξ / (4 * cL_real) := by
        have hdiff : G_kern p1 - G_kern p0 = deriv G_kern ξ * z := by
          rw [hslope, div_mul_cancel₀ _ hz0.ne']
        have hnum : sh_twoPt p0 p1 = z - (G_kern p1 - G_kern p0) / (4 * cL_real) := by
          have : sh_twoPt p0 p1 = (p1 - p0) - (G_kern p1 - G_kern p0) / (4 * cL_real) := by
            unfold sh_twoPt fSh_real; ring
          rwa [hlen] at this
        rw [hnum, hdiff, div_eq_iff hz0.ne']
        ring
      have hgpHi_mem := Bmem_GDerivPt hp1Hi_mem (by linarith) hp1Hi_lt
      have hgpHi_lb : gpHiLo ≤ G_deriv1 p1HiR := hgpHiLo_le _ hgpHi_mem
      have hanti : G_deriv1 p1HiR ≤ deriv G_kern ξ := by
        rw [← G_deriv1_eq_deriv (by linarith [hξ.1])]
        exact G_deriv1_strictAntiOn.antitoneOn
          ⟨by linarith [hξ.1], by linarith [hξ.2]⟩ ⟨by linarith, hp1Hi_lt⟩ (by linarith [hξ.2])
      rw [hsh_eq, hsh0R_def]
      have := div_le_div_of_nonneg_right (hgpHi_lb.trans hanti) h4cL_pos.le
      linarith

    -- 4. `gWLo` bounds `Spair_twoPt b.alR p0 p1` from below
    have hgW_ok : (GValEncl p0Lo p1Hi).ok = true := B.lowerBall_ok (B.pos_ok hgW_posB)
    obtain ⟨gWR, hgW_mem, hgW_le⟩ := exists_lbOf hgW_ok
    have hgW_pos : 0 < gWR := B.pos_sound hgW_posB hgW_mem
    have hSp_lb : gWR ≤ Spair_twoPt b.alR p0 p1 := by
      have hg0_mem := Bmem_GValEncl hp0Lo_mem hp1Hi_mem (by linarith) (by linarith)
        ⟨hp0_in.1, hp0_in.2.trans hp0_order.2.le⟩
      have hg1_mem := Bmem_GValEncl hp0Lo_mem hp1Hi_mem (by linarith) (by linarith)
        ⟨hp1_order.1.le.trans hp1_in.1, hp1_in.2⟩
      have hg0_lb : gWR ≤ G_kern p0 := hgW_le _ hg0_mem
      have hg1_lb : gWR ≤ G_kern p1 := hgW_le _ hg1_mem
      unfold Spair_twoPt
      calc gWR = b.alR * gWR + (1 - b.alR) * gWR := by ring
        _ ≤ b.alR * G_kern p1 + (1 - b.alR) * G_kern p0 :=
          add_le_add (mul_le_mul_of_nonneg_left hg1_lb hal0.le)
            (mul_le_mul_of_nonneg_left hg0_lb hal1.le)

    -- 5. Combine with `B.lt muB lb0 = true`
    have hlb0_mem : Bmem lb0 (((kode / 4) * (m20R * gWR)) / sh0R ^ 2) :=
      Bmem_div (Bmem_mul (Bmem_div hkode_mem Bmem_four) (Bmem_mul hm20_mem hgW_mem))
        (Bmem_sq hsh0_mem)
    have hmu_lt : b.muR < ((kode / 4) * (m20R * gWR)) / sh0R ^ 2 :=
      B.lt_sound hmu_ltB hmu_mem hlb0_mem
    refine ⟨hD_nn, ?_⟩
    have hsh_sq : (sh_twoPt p0 p1 / z) ^ 2 ≤ sh0R ^ 2 :=
      pow_le_pow_left₀ hsh_div_le.1 hsh_div_le.2 2
    have h1 : b.muR * (sh_twoPt p0 p1 / z) ^ 2 ≤ (kode / 4) * (m20R * gWR) := by
      have hlt' := (lt_div_iff₀ (sq_pos_of_pos hsh0_pos)).mp hmu_lt
      exact (mul_le_mul_of_nonneg_left hsh_sq hmu0.le).trans hlt'.le
    have hsz_pos : 0 < (s_real d) ^ 2 * z ^ 2 := by positivity
    have h2 : b.muR * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 ≤
        ((kode / 4) * (m20R * gWR)) * ((s_real d) ^ 2 * z ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hsz_pos.le
      have hlhs : b.muR * (sh_twoPt p0 p1 / z) ^ 2 * ((s_real d) ^ 2 * z ^ 2) =
          b.muR * (s_real d) ^ 2 * (sh_twoPt p0 p1) ^ 2 := by field_simp [hz0.ne']
      rwa [hlhs] at hmul
    have h3 : ((kode / 4) * (m20R * gWR)) * ((s_real d) ^ 2 * z ^ 2) ≤
        D_twoPt p0 p1 d * Spair_twoPt b.alR p0 p1 := by
      have hk_s : (kode / 4) * (s_real d) ^ 2 ≤ d * (1 - d) := by
        have := mul_le_mul_of_nonneg_right hkode_le (sq_nonneg (s_real d))
        have eq : 4 * d * (1 - d) / (s_real d) ^ 2 * (s_real d) ^ 2 = 4 * d * (1 - d) := by
          field_simp [hs_pos.ne']
        linarith
      have hmk : ((kode / 4) * (m20R * gWR)) * ((s_real d) ^ 2 * z ^ 2) =
          (((kode / 4) * (s_real d) ^ 2) * z ^ 2 * m20R) * gWR := by ring
      rw [hmk]
      have h4 : ((kode / 4) * (s_real d) ^ 2) * z ^ 2 * m20R ≤ D_twoPt p0 p1 d := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_s (sq_nonneg z)) hm20_pos.le
        exact this.trans hD_lb
      exact mul_le_mul h4 hSp_lb hgW_pos.le hD_nn
    have hextra : 0 ≤ D_twoPt p0 p1 d * (b.lamR * D_twoPt p0 p1 d) := by positivity
    linarith [show D_twoPt p0 p1 d * (Spair_twoPt b.alR p0 p1 + b.lamR * D_twoPt p0 p1 d) =
      D_twoPt p0 p1 d * Spair_twoPt b.alR p0 p1 + D_twoPt p0 p1 d * (b.lamR * D_twoPt p0 p1 d) by ring]

end YuHalf.Check2


