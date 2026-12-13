-- Prove2me | Definitions.hex_ca.hex_be.Def_VSubmissionRecordRunGeometry
-- name    : VSubmissionRecordRunGeometry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:31:01.093554+00:00
-- url     : https://prove2.me/theorems/cabe946f-e904-57c9-9f4c-77451938ff01
-- title:
--   Van der Waerden module Submission.Record.RunGeometry
-- statement:
--   Module `Submission.Record.RunGeometry` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_5e.hex_ba.Def_VSubmissionRecordRunCoding
import Definitions.hex_6f.hex_c3.Def_VSubmissionOAICombinatoricsProgressionColoringHeavyReturnSeparation
import Definitions.hex_fe.hex_70.Def_VSubmissionOAICombinatoricsProgressionColoringShortPeriodPath
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

theorem interval_between (A B lo hi s t v : ℝ) (hst : s ≤ t) (htv : t ≤ v)
    (hs : lo ≤ A + s * B ∧ A + s * B < hi)
    (hv : lo ≤ A + v * B ∧ A + v * B < hi) : lo ≤ A + t * B ∧ A + t * B < hi := by
  rcases le_total 0 B with hB | hB
  · have h₁ := mul_le_mul_of_nonneg_right hst hB
    have h₂ := mul_le_mul_of_nonneg_right htv hB
    constructor <;> linarith [hs.1, hv.2]
  · have h₁ := mul_le_mul_of_nonpos_right hst hB
    have h₂ := mul_le_mul_of_nonpos_right htv hB
    constructor <;> linarith [hv.1, hs.2]

/-- For an affine path modulo integer translations, short total motion and a
narrow half-open test interval force endpoint occurrences into the same lift. -/
theorem circle_interval_between (A B lo hi s t v xs xt xv : ℝ)
    (hst : s ≤ t) (htv : t ≤ v) (hw : hi - lo ≤ 1 / 2)
    (hmotion : |(v - s) * B| < 1 / 2)
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (hxt : 0 ≤ xt ∧ xt < 1)
    (hs : lo ≤ xs ∧ xs < hi) (hv : lo ≤ xv ∧ xv < hi)
    (zs zt zv : ℤ) (hes : xs - (A + s * B) = zs)
    (het : xt - (A + t * B) = zt) (hev : xv - (A + v * B) = zv) :
    lo ≤ xt ∧ xt < hi := by
  have hz : zs = zv := by
    have habs : |xv - xs| < 1 / 2 := abs_lt.mpr (by constructor <;> linarith [hs.1, hs.2, hv.1, hv.2])
    have hd : |((zv - zs : ℤ) : ℝ)| < 1 := by
      push_cast
      have heq : (zv : ℝ) - zs = (xv - xs) - (v - s) * B := by linarith
      rw [heq]
      exact (abs_sub _ _).trans_lt (by linarith)
    have hcast : (|(zv - zs)| : ℤ) < 1 := by exact_mod_cast hd
    have := abs_lt.mp hcast
    omega
  have hstart : A + (zs : ℝ) + s * B = xs := by linarith [hes]
  have hend : A + (zs : ℝ) + v * B = xv := by
    rw [show (zs : ℝ) = (zv : ℝ) by exact_mod_cast hz]
    linarith [hev]
  have hsLift : lo ≤ A + (zs : ℝ) + s * B ∧ A + (zs : ℝ) + s * B < hi := by
    rw [hstart]; exact hs
  have hvLift : lo ≤ A + (zs : ℝ) + v * B ∧ A + (zs : ℝ) + v * B < hi := by
    rw [hend]; exact hv
  have ham : lo ≤ (A + zs) + t * B ∧ (A + zs) + t * B < hi := by
    exact interval_between _ _ _ _ _ _ _ hst htv hsLift hvLift
  have hcast : |((zt - zs : ℤ) : ℝ)| < 1 := by
    push_cast
    apply abs_lt.mpr
    constructor <;> linarith [ham.1, ham.2, hxt.1, hxt.2, het]
  have hzero : (|(zt - zs)| : ℤ) < 1 := by exact_mod_cast hcast
  have heq : zt = zs := by have := abs_lt.mp hzero; omega
  have hxt_eq : xt = (A + zs) + t * B := by rw [← heq]; linarith [het]
  rw [hxt_eq]
  exact ham

namespace IsHeavyLabelReturn

variable {mesh : AdaptiveMesh} {q D lam Ucount k M j h : ℕ} {hU : 0 < Ucount}
  {a d : CyclicGroup q D} {beta : (Fin D → Fin Ucount) × (Fin D → mesh.Label)}
  (R : IsHeavyLabelReturn mesh q D lam Ucount k M hU a d beta j h)

include R

/-- Exact run coding of any occurring literal label on an actual short-period
progression. The *same* closest return serves all label fibers. -/
theorem shortPeriod_runCode (hq : 0 < q)
    (hwidth : 1 / (Ucount : ℝ) ≤ mesh.H) (hUhalf : 1 / (Ucount : ℝ) ≤ 1 / 2)
    (hySmall : 8 * (M : ℝ) * mesh.H < 1)
    (hbox : 2 * mesh.H * ((k : ℝ) + 1) < 1)
    (β : (Fin D → Fin Ucount) × (Fin D → mesh.Label))
    (hocc : ∃ i : Fin k, literalFullLabel mesh q D lam Ucount hU (a + i.val • d) = β) :
    ∃ C : RunCode h k, ∀ i : Fin k,
      literalFullLabel mesh q D lam Ucount hU (a + i.val • d) = β ↔ C.Contains i := by
  classical
  let w : Fin k → _ := fun i => literalFullLabel mesh q D lam Ucount hU (a + i.val • d)
  have hsmall : 4 * (M : ℝ) * mesh.H < 1 := by linarith
  have hres (i l : Fin k) (hi : w i = β) (hl : w l = β) :
      i.val % h = l.val % h := by
    have hd := OAI.QuantitativeVanDerWaerden.IsHeavyLabelReturn.same_label_divides
      R hq hwidth hsmall i.val i.isLt l.val l.isLt (hi.trans hl.symm)
    exact Nat.modEq_iff_dvd.mpr hd
  obtain ⟨T, _, _, hx, hy⟩ :=
    OAI.QuantitativeVanDerWaerden.IsHeavyLabelReturn.primitive_return_path R hq
  let u (c : Fin D) := xRep q D (a + (j + h) • d) c - xRep q D (a + j • d) c
  have hh : (0 : ℝ) < h := by exact_mod_cast R.gap_pos
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k from Nat.zero_lt_of_lt R.end_lt)
  have hhalf (c : Fin D) : (k : ℝ) * |(lam : ℝ) * u c / h| < 1 / 2 := by
    rw [abs_div, abs_of_pos hh, ← mul_div_assoc, ← R.dilation_eq c]
    apply (div_lt_iff₀ hh).2
    have hr := (le_div_iff₀ hk).mp (R.y_rate c)
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast R.gap_pos
    linarith [show (0 : ℝ) ≤ (M : ℝ) * mesh.H by
      exact mul_nonneg (Nat.cast_nonneg _) mesh.H_pos.le]
  apply exists_runCode R.gap_pos w β hocc hres
  intro i m l him hml hr hi hl
  have hrl := hres i l hi hl
  apply (literalFullLabel_eq_iff_mem_rectangle mesh q D lam Ucount hU _ β).2
  have hiR := (literalFullLabel_eq_iff_mem_rectangle mesh q D lam Ucount hU _ β).1 hi
  have hlR := (literalFullLabel_eq_iff_mem_rectangle mesh q D lam Ucount hU _ β).1 hl
  have h₁ : (i.val : ℝ) ≤ m.val := by exact_mod_cast (show i.val ≤ m.val from him)
  have h₂ : (m.val : ℝ) ≤ l.val := by exact_mod_cast (show m.val ≤ l.val from hml)
  constructor
  · intro c
    let A := xRep q D a c + (i.val : ℝ) / h * (T c : ℝ)
    let B := u c / h
    have hpath (n : Fin k) (hn : i.val % h = n.val % h) : ∃ z : ℤ,
        xRep q D (a + n.val • d) c - (A + (n.val : ℝ) * B) = z := by
      have hd : (h : ℤ) ∣ (n.val : ℤ) - i.val := Nat.modEq_iff_dvd.mp hn
      obtain ⟨e, he⟩ := hd
      obtain ⟨z, hz⟩ := hx n.val c
      have heR : (n.val : ℝ) - i.val = (h : ℝ) * e := by exact_mod_cast he
      refine ⟨z + e * T c, ?_⟩
      push_cast
      have hdiff : (n.val : ℝ) / h - (i.val : ℝ) / h = e := by
        rw [← sub_div, heR]; field_simp [ne_of_gt hh]
      dsimp [A, B]
      change xRep q D (a + n.val • d) c - xRep q D a c -
        (n.val : ℝ) / h * ((T c : ℝ) + u c) = _ at hz
      linear_combination hz + hdiff * (T c : ℝ)
    obtain ⟨zi, hzi⟩ := hpath i rfl
    obtain ⟨zm, hzm⟩ := hpath m hr
    obtain ⟨zl, hzl⟩ := hpath l hrl
    have hmotion : |((l.val : ℝ) - i.val) * B| < 1 / 2 := by
      have hdiff : 0 ≤ (l.val : ℝ) - i.val := by linarith
      have hlk : (l.val : ℝ) < k := by exact_mod_cast l.isLt
      have hik : (0 : ℝ) ≤ i.val := by positivity
      have hu := (le_div_iff₀ hk).mp (R.x_rate c)
      have hhh : (1 : ℝ) ≤ h := by exact_mod_cast R.gap_pos
      have hB : |B| ≤ |u c| := by
        dsimp [B]
        rw [abs_div, abs_of_pos hh]
        exact div_le_self (abs_nonneg _) hhh
      rw [abs_mul, abs_of_nonneg hdiff]
      calc
        ((l.val : ℝ) - i.val) * |B| ≤ (k : ℝ) * |u c| :=
          mul_le_mul (by linarith) hB (abs_nonneg _) hk.le
        _ ≤ 2 * (M : ℝ) * (1 / (Ucount : ℝ)) := by simpa only [mul_comm] using hu
        _ ≤ 2 * (M : ℝ) * mesh.H := mul_le_mul_of_nonneg_left hwidth (by positivity)
        _ < 1 / 2 := by linarith
    have hend := literalFullLabel_first_endpoints mesh D Ucount hU β c
    apply circle_interval_between A B _ _ _ _ _ _ _ _ h₁ h₂ _ hmotion hend.1 hend.2.2
      (xRep_mem q D (a + m.val • d) c) (hiR.1 c) (hlR.1 c) zi zm zl hzi hzm hzl
    exact (UniformMesh.width_eq Ucount (β.1 c)).trans_le hUhalf
  · intro c
    let B := (lam : ℝ) * u c / h
    let A := yRep q D lam (a + i.val • d) c - (i.val : ℝ) * B
    have hpathY (n : Fin k) (hn : i.val % h = n.val % h) :
        ∃ z : ℤ, yRep q D lam (a + n.val • d) c - (A + (n.val : ℝ) * B) = z := by
      have hd : (h : ℤ) ∣ (n.val : ℤ) - i.val := Nat.modEq_iff_dvd.mp hn
      obtain ⟨e, he⟩ := hd
      have heR : (n.val : ℝ) - i.val = (h : ℝ) * e := by exact_mod_cast he
      have hratio : (n.val : ℝ) / h - (i.val : ℝ) / h = e := by
        rw [← sub_div, heR]
        field_simp [ne_of_gt hh]
      obtain ⟨zn, hzn⟩ := hy n.val c
      obtain ⟨zi, hzi⟩ := hy i.val c
      have hdelta : yRep q D lam (a + n.val • d) c -
          yRep q D lam (a + i.val • d) c -
          ((n.val : ℝ) / h - (i.val : ℝ) / h) *
            ((lam : ℝ) * ((T c : ℝ) + u c)) = (zn : ℝ) - zi := by
        linear_combination hzn - hzi
      rw [hratio] at hdelta
      have hmain : yRep q D lam (a + n.val • d) c -
          yRep q D lam (a + i.val • d) c -
            (e : ℝ) * (lam : ℝ) * u c =
            (zn : ℝ) - zi + (e : ℝ) * (lam : ℝ) * T c := by
        calc
          _ = (yRep q D lam (a + n.val • d) c -
              yRep q D lam (a + i.val • d) c -
                (e : ℝ) * (lam : ℝ) * ((T c : ℝ) + u c)) +
                (e : ℝ) * (lam : ℝ) * T c := by ring
          _ = _ := by
            have hdelta' := hdelta
            ring_nf at hdelta' ⊢
            linarith
      have hbu : (n.val : ℝ) * B - (i.val : ℝ) * B =
          (e : ℝ) * (lam : ℝ) * u c := by
        dsimp [B]
        field_simp [ne_of_gt hh]
        rw [heR]
        ring
      refine ⟨zn - zi + e * (lam : ℤ) * T c, ?_⟩
      change yRep q D lam (a + n.val • d) c -
        (yRep q D lam (a + i.val • d) c - (i.val : ℝ) * B +
          (n.val : ℝ) * B) =
        ((zn - zi + e * (lam : ℤ) * T c : ℤ) : ℝ)
      rw [show yRep q D lam (a + n.val • d) c -
          (yRep q D lam (a + i.val • d) c - (i.val : ℝ) * B +
            (n.val : ℝ) * B) =
          yRep q D lam (a + n.val • d) c -
            yRep q D lam (a + i.val • d) c -
              ((n.val : ℝ) * B - (i.val : ℝ) * B) by ring]
      rw [hbu]
      push_cast
      exact hmain
    obtain ⟨zi, hzi⟩ := hpathY i rfl
    obtain ⟨zm, hzm⟩ := hpathY m hr
    obtain ⟨zl, hzl⟩ := hpathY l hrl
    have hmotionY : |((l.val : ℝ) - i.val) * B| < 1 / 2 := by
      have hdiff : 0 ≤ (l.val : ℝ) - i.val := by linarith
      have hle : (l.val : ℝ) - i.val ≤ k := by
        have hlk : (l.val : ℝ) < k := by exact_mod_cast l.isLt
        have hik : (0 : ℝ) ≤ i.val := by positivity
        linarith
      rw [abs_mul, abs_of_nonneg hdiff]
      exact (mul_le_mul_of_nonneg_right hle (abs_nonneg B)).trans_lt (hhalf c)
    have hendY := literalFullLabel_second_endpoints mesh D Ucount β c
    have hyi := yRep_mem q D lam (a + i.val • d) c
    have hym := yRep_mem q D lam (a + m.val • d) c
    have hyl := yRep_mem q D lam (a + l.val • d) c
    have hzi' : yRep q D lam (a + i.val • d) c + 1 / 2 -
        ((A + 1 / 2) + (i.val : ℝ) * B) = zi := by
      calc
        _ = yRep q D lam (a + i.val • d) c - (A + (i.val : ℝ) * B) := by ring
        _ = zi := hzi
    have hzm' : yRep q D lam (a + m.val • d) c + 1 / 2 -
        ((A + 1 / 2) + (m.val : ℝ) * B) = zm := by
      calc
        _ = yRep q D lam (a + m.val • d) c - (A + (m.val : ℝ) * B) := by ring
        _ = zm := hzm
    have hzl' : yRep q D lam (a + l.val • d) c + 1 / 2 -
        ((A + 1 / 2) + (l.val : ℝ) * B) = zl := by
      calc
        _ = yRep q D lam (a + l.val • d) c - (A + (l.val : ℝ) * B) := by ring
        _ = zl := hzl
    have hwidthY : mesh.width (β.2 c) ≤ 1 / 2 := by
      have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast (show 2 ≤ k + 1 by omega)
      have hmul := mul_le_mul_of_nonneg_left hk1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) mesh.H_pos.le)
      have hsmallH : 2 * mesh.H < 1 / 2 := by nlinarith [hmul, hbox]
      exact (mesh.width_le_two_H (β.2 c)).trans (le_of_lt hsmallH)
    have hwidthY' : mesh.right (β.2 c) - mesh.left (β.2 c) ≤ 1 / 2 := by
      change mesh.right (β.2 c) - mesh.left (β.2 c) ≤ 1 / 2 at hwidthY
      exact hwidthY
    have hmid := circle_interval_between (A + 1 / 2) B
      (mesh.left (β.2 c) + 1 / 2) (mesh.right (β.2 c) + 1 / 2)
      (i.val : ℝ) (m.val : ℝ) (l.val : ℝ)
      (yRep q D lam (a + i.val • d) c + 1 / 2)
      (yRep q D lam (a + m.val • d) c + 1 / 2)
      (yRep q D lam (a + l.val • d) c + 1 / 2)
      h₁ h₂ (by linarith [hwidthY']) hmotionY
      (by linarith [hendY.1]) (by linarith [hendY.2.2])
      (by constructor <;> nlinarith [hym.1, hym.2])
      (by constructor <;> linarith [(hiR.2 c).1, (hiR.2 c).2])
      (by constructor <;> linarith [(hlR.2 c).1, (hlR.2 c).2])
      zi zm zl hzi' hzm' hzl'
    constructor <;> linarith [hmid.1, hmid.2]

/-- The short-period heavy positions and their prescribed outer colors are
recoverable without a complete label word. No discarded positions lie in a
heavy label fiber. -/
theorem shortPeriod_heavyColorCode (hq : 0 < q)
    (hwidth : 1 / (Ucount : ℝ) ≤ mesh.H) (hUhalf : 1 / (Ucount : ℝ) ≤ 1 / 2)
    (hySmall : 8 * (M : ℝ) * mesh.H < 1)
    (hbox : 2 * mesh.H * ((k : ℝ) + 1) < 1)
    (color : ((Fin D → Fin Ucount) × (Fin D → mesh.Label)) → Bool) (Ms : ℕ) :
    let word : Fin k → _ := fun i => literalFullLabel mesh q D lam Ucount hU (a + i.val • d)
    ∃ code : ColoredRunDescriptions h k Ms, ∀ i b,
      HasRunColor code i b ↔
        k < Ms * (Finset.univ.filter (fun j => word j = word i)).card ∧ color (word i) = b := by
  classical
  dsimp only
  let word : Fin k → _ := fun i => literalFullLabel mesh q D lam Ucount hU (a + i.val • d)
  let s : Finset _ := (Finset.univ.image word).filter
    (fun β => k < Ms * (Finset.univ.filter (fun j => word j = β)).card)
  obtain ⟨code, hc⟩ := exists_coloredRunDescriptions word color s
    (heavy_label_card_le word s Ms (fun _ hb => (Finset.mem_filter.mp hb).2)) (by
      intro β hb
      have hocc : ∃ i, word i = β := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
        exact ⟨i, hi⟩
      exact OAI.QuantitativeVanDerWaerden.IsHeavyLabelReturn.shortPeriod_runCode
        R hq hwidth hUhalf hySmall hbox β hocc)
  refine ⟨code, fun i b => ?_⟩
  have hi : word i ∈ Finset.univ.image word := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simpa only [s, Finset.mem_filter, hi, true_and] using hc i b

end IsHeavyLabelReturn
end OAI.QuantitativeVanDerWaerden


