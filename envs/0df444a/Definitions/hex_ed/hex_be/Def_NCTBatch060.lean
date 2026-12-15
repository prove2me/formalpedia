-- Prove2me | Definitions.hex_ed.hex_be.Def_NCTBatch060
-- name    : NCTBatch060
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:20:53.147386+00:00
-- url     : https://prove2.me/theorems/edbe6411-eebb-58dc-8f4e-e2e759ff3434
-- title:
--   Costs of copying and reading interpreter tapes
-- statement:
--   The routine bounds account for copying a tree and for operations on the input tapes. The description formulas give the size and location of the tape fragments used by the simulator.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/TM/Interp/Desc.lean
--   Companion modules in the same revision include MIPRE.TM.Interp.CopyTreeCharge, MIPRE.TM.Interp.InputRoutines.

import Definitions.hex_83.hex_6c.Def_NCTBatch059
import Definitions.hex_ae.hex_e0.Def_NCTBatch044

/- MIPRE.TM.Interp.CopyTreeCharge -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The charged `copyTree`

`copyTree src (some t) true` copies `S(v)` and pops one budget cell per bit: with a budget
of at least `|v|` it succeeds (`exec_copyTree_charge`), otherwise it halts
(`exec_copyTree_charge_fail`).
-/

namespace MIPRE.TM.Interp

open Turing MultiInputTM Phase MIPRE.Cost

variable {input : Fin 7 → List Sym}

/-- The scan of the charged copy over `S(v)` from `d ≥ 1` pending subtrees and a budget of
`r ≥ |v|`. -/
theorem copyTree_scan_charge {k : ProgId} {pc : Fin maxPc} {src t : WT}
    (hins : instrAt k pc = .copyTree src (some t) true) (hpc : pc.val + 1 < maxPc)
    (hst : src ≠ t) (hsc : src ≠ CNT) (htc : t ≠ CNT) (hsb : src ≠ BUD) (htb : t ≠ BUD) (v : Data) :
    ∀ (c : Cfg input) (d r : ℕ), c.state = some ⟨k, pc, p1⟩ → 1 ≤ d →
      Unary (c.workTapes CNT) d → c.workTapePos CNT = d →
      Unary (c.workTapes BUD) r → c.workTapePos BUD = r → v.size ≤ r →
      Holds (c.workTapes src) (c.workTapePos src) (S v) →
    ∃ n ≤ 4 * v.size, ∃ c', Reach c n c' [] ∧ c'.state = scanExit k pc hpc d ∧
      Untouched c c' [] [src, CNT, t, BUD] ∧
      c'.workTapes src = c.workTapes src ∧ c'.workTapePos src = c.workTapePos src + v.size ∧
      Unary (c'.workTapes CNT) (d - 1) ∧ c'.workTapePos CNT = d - 1 ∧
      Unary (c'.workTapes BUD) (r - v.size) ∧ c'.workTapePos BUD = ((r - v.size : ℕ) : ℤ) ∧
      DstEff t c c' (S v) := by
  have hcb : CNT ≠ BUD := by decide
  induction v with
  | nil =>
    intro c d r hq hd hcnt hcp hbud hbp hr hsrc
    simp only [Data.size_nil] at hr
    have hread : c.workTapes src (c.workTapePos src) = some .zero := by
      simpa using hsrc.head
    -- step 1
    have h1 := step_instr hq hins
    simp only [execInstr, workTapeSymbols_eq, hread, if_true, Act.mw_out, Act.ww_out, Act.base_out,
      Option.toList_none, Act.mw_next, Act.ww_next, Act.base_next, resolve_stay] at h1
    set c₁ := applyAct ((((((Act.base (.stay p2)).mw src 1).mw CNT (-1)).mw BUD (-1)).ww t
      (some .zero)).mw t 1) (some ⟨k, pc, p2⟩) c with hc₁
    have hu₁ : Untouched c c₁ [] [src, CNT, t, BUD] :=
      untouched_applyAct ⟨fun j _ => rfl, fun d hd => by
        have h1 : d ≠ src := fun e => hd (by simp [e])
        have h2 : d ≠ CNT := fun e => hd (by simp [e])
        have h3 : d ≠ t := fun e => hd (by simp [e])
        have h4 : d ≠ BUD := fun e => hd (by simp [e])
        simp [Act.mw_works_of_ne _ h1, Act.mw_works_of_ne _ h2, Act.mw_works_of_ne _ h3,
          Act.mw_works_of_ne _ h4, Act.ww_works_of_ne _ h3]⟩ _ _
    have hsrc₁ : c₁.workTapes src = c.workTapes src := by
      rw [hc₁, applyAct_workTapes_of_none _ _ _ src (by
        simp [Act.mw_works_of_ne _ hst, Act.ww_works_of_ne _ hst, Act.mw_works_of_ne _ hsc,
          Act.mw_works_of_ne _ hsb])]
    have hsrcp₁ : c₁.workTapePos src = c.workTapePos src + 1 := by
      simp [hc₁, Act.mw_works_of_ne _ hst, Act.ww_works_of_ne _ hst, Act.mw_works_of_ne _ hsc,
        Act.mw_works_of_ne _ hsb]
    have hcnt₁ : c₁.workTapes CNT = c.workTapes CNT := by
      rw [hc₁, applyAct_workTapes_of_none _ _ _ CNT (by
        simp [Act.mw_works_of_ne _ htc.symm, Act.ww_works_of_ne _ htc.symm,
          Act.mw_works_of_ne _ hsc.symm, Act.mw_works_of_ne _ hcb])]
    have hcp₁ : c₁.workTapePos CNT = ((d - 1 : ℕ) : ℤ) := by
      simp [hc₁, Act.mw_works_of_ne _ htc.symm, Act.ww_works_of_ne _ htc.symm,
        Act.mw_works_of_ne _ hsc.symm, Act.mw_works_of_ne _ hcb, hcp]
      omega
    have hbud₁ : c₁.workTapes BUD = c.workTapes BUD := by
      rw [hc₁, applyAct_workTapes_of_none _ _ _ BUD (by
        simp [Act.mw_works_of_ne _ htb.symm, Act.ww_works_of_ne _ htb.symm,
          Act.mw_works_of_ne _ hsb.symm, Act.mw_works_of_ne _ hcb.symm,
          Act.ww_works_of_ne _ hcb.symm])]
    have hbp₁ : c₁.workTapePos BUD = ((r - 1 : ℕ) : ℤ) := by
      simp [hc₁, Act.mw_works_of_ne _ htb.symm, Act.ww_works_of_ne _ htb.symm,
        Act.mw_works_of_ne _ hsb.symm, Act.mw_works_of_ne _ hcb.symm, Act.ww_works_of_ne _ hcb.symm,
        hbp]
      omega
    have ht₁ : c₁.workTapes t = Function.update (c.workTapes t) (c.workTapePos t) (some .zero) := by
      rw [hc₁, applyAct_workTapes_of_some _ _ _ t (s := some .zero) (by simp)]
    have htp₁ : c₁.workTapePos t = c.workTapePos t + 1 := by simp [hc₁]
    -- step 2: the budget check, the counter pop
    have hbread : c₁.workTapes BUD (c₁.workTapePos BUD) = some .one := by
      rw [hbud₁, hbp₁, hbud.cell]; rw [if_pos]; omega
    have h2 := step_instr (c := c₁) (k := k) (pc := pc) (ph := p2) (by simp [hc₁]) hins
    simp only [execInstr, workTapeSymbols_eq, hbread, if_true, Act.mw_out, Act.ww_out, Act.base_out,
      Option.toList_none, Act.mw_next, Act.ww_next, Act.base_next, resolve_stay] at h2
    set c₂ := applyAct ((((Act.base (.stay p3)).ww CNT none).mw CNT (-1)).ww BUD none)
      (some ⟨k, pc, p3⟩) c₁ with hc₂
    have hu₂ : Untouched c₁ c₂ [] [CNT, BUD] :=
      untouched_applyAct ⟨fun j _ => rfl, fun d hd => by
        have h2 : d ≠ CNT := fun e => hd (by simp [e])
        have h4 : d ≠ BUD := fun e => hd (by simp [e])
        simp [Act.mw_works_of_ne _ h2, Act.ww_works_of_ne _ h2, Act.ww_works_of_ne _ h4]⟩ _ _
    have hcnt₂ : Unary (c₂.workTapes CNT) (d - 1) := by
      rw [hc₂, applyAct_workTapes_of_some _ _ _ CNT (s := none) (by simp [Act.ww_works_of_ne _ hcb]),
        hcnt₁, hcp₁]
      have := hcnt
      rw [show d = d - 1 + 1 by omega] at this
      exact this.pop
    have hcp₂ : c₂.workTapePos CNT = (d : ℤ) - 2 := by
      simp [hc₂, hcp₁, Act.ww_works_of_ne _ hcb]; omega
    have hbud₂ : Unary (c₂.workTapes BUD) (r - 1) := by
      rw [hc₂, applyAct_workTapes_of_some _ _ _ BUD (s := none) (by simp), hbud₁, hbp₁]
      have := hbud
      rw [show r = r - 1 + 1 by omega] at this
      exact this.pop
    have hbp₂ : c₂.workTapePos BUD = ((r - 1 : ℕ) : ℤ) := by
      simp [hc₂, hbp₁, Act.mw_works_of_ne _ hcb.symm, Act.ww_works_of_ne _ hcb.symm]
    -- step 3
    have h3 := step_instr (c := c₂) (k := k) (pc := pc) (ph := p3) (by simp [hc₂]) hins
    simp only [execInstr, workTapeSymbols_eq] at h3
    rw [hcp₂, hcnt₂.cell] at h3
    have hu₃ : ∀ (n : Next) (c₀ : Cfg input) (q' : Option Ctl),
        Untouched c₀ (applyAct ((Act.base n).mw CNT 1) q' c₀) [] [CNT] := fun n c₀ q' =>
      untouched_applyAct ⟨fun j _ => rfl, fun d hd => by
        have h2 : d ≠ CNT := by simpa using hd
        simp [Act.mw_works_of_ne _ h2]⟩ _ _
    have hfin : ∀ (n : Next) (q' : Option Ctl),
        let c' := applyAct ((Act.base n).mw CNT 1) q' c₂
        Untouched c c' [] [src, CNT, t, BUD] ∧ c'.workTapes src = c.workTapes src ∧
        c'.workTapePos src = c.workTapePos src + (1 : ℕ) ∧ Unary (c'.workTapes CNT) (d - 1) ∧
        c'.workTapePos CNT = (d : ℤ) - 2 + 1 ∧ Unary (c'.workTapes BUD) (r - 1) ∧
        c'.workTapePos BUD = ((r - 1 : ℕ) : ℤ) ∧ DstEff t c c' [.zero] := by
      intro n q'
      refine ⟨((hu₁.trans hu₂).trans (hu₃ _ _ _)).mono (by simp) (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [applyAct_workTapes_of_none _ _ _ src (by simp [Act.mw_works_of_ne _ hsc]),
          hu₂.tapes (d := src) (by simp [hsc, hsb]), hsrc₁]
      · simp [Act.mw_works_of_ne _ hsc, hu₂.pos (d := src) (by simp [hsc, hsb]), hsrcp₁]
      · rw [applyAct_workTapes_of_none _ _ _ CNT (by simp)]; exact hcnt₂
      · simp [hcp₂]
      · rw [applyAct_workTapes_of_none _ _ _ BUD (by simp [Act.mw_works_of_ne _ hcb.symm])]
        exact hbud₂
      · simp [Act.mw_works_of_ne _ hcb.symm, hbp₂]
      · refine DstEff.single ?_ ?_
        · rw [applyAct_workTapes_of_none _ _ _ t (by simp [Act.mw_works_of_ne _ htc]),
            hu₂.tapes (d := t) (by simp [htc, htb]), ht₁]
        · simp [Act.mw_works_of_ne _ htc, hu₂.pos (d := t) (by simp [htc, htb]), htp₁]
    by_cases hd1 : d = 1
    · have hcell : (if 0 ≤ (d : ℤ) - 2 ∧ (d : ℤ) - 2 < ((d - 1 : ℕ) : ℤ) then some Sym.one
          else none) = none := by
        rw [if_neg]; omega
      rw [hcell] at h3
      simp only [Act.mw_out, Act.base_out, Option.toList_none, Act.mw_next, Act.base_next] at h3
      obtain ⟨hu, hs, hsp, hc, hcp', hb, hbp', hde⟩ := hfin .adv (resolve k pc .adv)
      refine ⟨3, by simp, _, ((h1.trans h2).trans h3).cast_out (by simp),
        by simp [scanExit, hd1, resolve_adv k pc hpc], hu, hs, by rw [hsp]; simp, hc,
        by rw [hcp']; omega, by simpa using hb, by simpa using hbp', by rw [S_nil]; exact hde⟩
    · have hcell : (if 0 ≤ (d : ℤ) - 2 ∧ (d : ℤ) - 2 < ((d - 1 : ℕ) : ℤ) then some Sym.one
          else none) = some Sym.one := by
        rw [if_pos]; omega
      rw [hcell] at h3
      simp only [Act.mw_out, Act.base_out, Option.toList_none, Act.mw_next, Act.base_next,
        resolve_stay] at h3
      obtain ⟨hu, hs, hsp, hc, hcp', hb, hbp', hde⟩ := hfin (.stay p1) (some ⟨k, pc, p1⟩)
      refine ⟨3, by simp, _, ((h1.trans h2).trans h3).cast_out (by simp),
        by simp [scanExit, hd1], hu, hs, by rw [hsp]; simp, hc,
        by rw [hcp']; omega, by simpa using hb, by simpa using hbp', by rw [S_nil]; exact hde⟩
  | cons a b iha ihb =>
    intro c d r hq hd hcnt hcp hbud hbp hr hsrc
    simp only [Data.size_cons] at hr
    rw [S_cons] at hsrc
    have hread : c.workTapes src (c.workTapePos src) = some .one := hsrc.head
    -- step 1: the `1`
    have h1 := step_instr hq hins
    simp only [execInstr, workTapeSymbols_eq, hread, if_true, Act.mw_out, Act.ww_out, Act.base_out,
      Option.toList_none, Act.mw_next, Act.ww_next, Act.base_next, resolve_stay] at h1
    set c₁ := applyAct (((((((Act.base (.stay p4)).mw src 1).ww CNT (some .one)).mw CNT 1).mw BUD
      (-1)).ww t (some .one)).mw t 1) (some ⟨k, pc, p4⟩) c with hc₁
    have hu₁ : Untouched c c₁ [] [src, CNT, t, BUD] :=
      untouched_applyAct ⟨fun j _ => rfl, fun d hd => by
        have h1 : d ≠ src := fun e => hd (by simp [e])
        have h2 : d ≠ CNT := fun e => hd (by simp [e])
        have h3 : d ≠ t := fun e => hd (by simp [e])
        have h4 : d ≠ BUD := fun e => hd (by simp [e])
        simp [Act.mw_works_of_ne _ h1, Act.mw_works_of_ne _ h2, Act.mw_works_of_ne _ h3,
          Act.mw_works_of_ne _ h4, Act.ww_works_of_ne _ h3, Act.ww_works_of_ne _ h2]⟩ _ _
    have hsrc₁ : c₁.workTapes src = c.workTapes src := by
      rw [hc₁, applyAct_workTapes_of_none _ _ _ src (by
        simp [Act.mw_works_of_ne _ hst, Act.ww_works_of_ne _ hst, Act.mw_works_of_ne _ hsc,
          Act.ww_works_of_ne _ hsc, Act.mw_works_of_ne _ hsb])]
    have hsrcp₁ : c₁.workTapePos src = c.workTapePos src + 1 := by
      simp [hc₁, Act.mw_works_of_ne _ hst, Act.ww_works_of_ne _ hst, Act.mw_works_of_ne _ hsc,
        Act.ww_works_of_ne _ hsc, Act.mw_works_of_ne _ hsb]
    have hcnt₁ : Unary (c₁.workTapes CNT) (d + 1) := by
      rw [hc₁, applyAct_workTapes_of_some _ _ _ CNT (s := some .one) (by
        simp [Act.mw_works_of_ne _ htc.symm, Act.ww_works_of_ne _ htc.symm,
          Act.mw_works_of_ne _ hcb]), hcp]
      exact hcnt.push
    have hcp₁ : c₁.workTapePos CNT = d + 1 := by
      simp [hc₁, Act.mw_works_of_ne _ htc.symm, Act.ww_works_of_ne _ htc.symm,
        Act.mw_works_of_ne _ hcb, hcp]
    have hbud₁ : c₁.workTapes BUD = c.workTapes BUD := by
      rw [hc₁, applyAct_workTapes_of_none _ _ _ BUD (by
        simp [Act.mw_works_of_ne _ htb.symm, Act.ww_works_of_ne _ htb.symm,
          Act.mw_works_of_ne _ hsb.symm, Act.mw_works_of_ne _ hcb.symm,
          Act.ww_works_of_ne _ hcb.symm])]
    have hbp₁ : c₁.workTapePos BUD = ((r - 1 : ℕ) : ℤ) := by
      simp [hc₁, Act.mw_works_of_ne _ htb.symm, Act.ww_works_of_ne _ htb.symm,
        Act.mw_works_of_ne _ hsb.symm, Act.mw_works_of_ne _ hcb.symm, Act.ww_works_of_ne _ hcb.symm,
        hbp]
      omega
    have ht₁ : c₁.workTapes t = Function.update (c.workTapes t) (c.workTapePos t) (some .one) := by
      rw [hc₁, applyAct_workTapes_of_some _ _ _ t (s := some .one) (by simp)]
    have htp₁ : c₁.workTapePos t = c.workTapePos t + 1 := by simp [hc₁]
    have hde₁ : DstEff t c c₁ [.one] := DstEff.single ht₁ htp₁
    -- step 2: the budget check
    have hbread : c₁.workTapes BUD (c₁.workTapePos BUD) = some .one := by
      rw [hbud₁, hbp₁, hbud.cell]; rw [if_pos]; omega
    have h2 := step_instr (c := c₁) (k := k) (pc := pc) (ph := p4) (by simp [hc₁]) hins
    simp only [execInstr, workTapeSymbols_eq, hbread, Act.ww_out, Act.base_out, Option.toList_none,
      Act.ww_next, Act.base_next, resolve_stay] at h2
    set c₂ := applyAct ((Act.base (.stay p1)).ww BUD none) (some ⟨k, pc, p1⟩) c₁ with hc₂
    have hu₂ : Untouched c₁ c₂ [] [BUD] :=
      untouched_applyAct ⟨fun j _ => rfl, fun d hd => by
        have h4 : d ≠ BUD := by simpa using hd
        simp [Act.ww_works_of_ne _ h4]⟩ _ _
    have hbud₂ : Unary (c₂.workTapes BUD) (r - 1) := by
      rw [hc₂, applyAct_workTapes_of_some _ _ _ BUD (s := none) (by simp), hbud₁, hbp₁]
      have := hbud
      rw [show r = r - 1 + 1 by omega] at this
      exact this.pop
    have hbp₂ : c₂.workTapePos BUD = ((r - 1 : ℕ) : ℤ) := by simp [hc₂, hbp₁]
    -- the left subtree
    obtain ⟨na, hna, c₃, hr₃, hst₃, hu₃, hsrc₃, hsrcp₃, hcnt₃, hcp₃, hbud₃, hbp₃, hde₃⟩ :=
      iha c₂ (d + 1) (r - 1) (by simp [hc₂]) (by omega)
        (by rw [hu₂.tapes (d := CNT) (by simp [hcb])]; exact hcnt₁)
        (by rw [hu₂.pos (d := CNT) (by simp [hcb]), hcp₁]; push_cast; ring) hbud₂ hbp₂ (by omega)
        (by rw [hu₂.tapes (d := src) (by simp [hsb]), hu₂.pos (d := src) (by simp [hsb]), hsrc₁,
          hsrcp₁]; exact hsrc.tail.of_append_left)
    have hst₃' : c₃.state = some ⟨k, pc, p1⟩ := by
      rw [hst₃, scanExit, if_neg (by omega)]
    -- the right subtree
    obtain ⟨nb, hnb, c₄, hr₄, hst₄, hu₄, hsrc₄, hsrcp₄, hcnt₄, hcp₄, hbud₄, hbp₄, hde₄⟩ :=
      ihb c₃ d (r - 1 - a.size) hst₃' hd (by simpa using hcnt₃) (by rw [hcp₃]; simp) hbud₃ hbp₃
        (by omega)
        (by
          rw [hsrc₃, hsrcp₃, hu₂.tapes (d := src) (by simp [hsb]), hu₂.pos (d := src) (by simp [hsb]),
            hsrc₁, hsrcp₁]
          have := hsrc.tail.of_append_right
          rw [length_S] at this
          convert this using 1)
    refine ⟨2 + na + nb, by rw [Data.size_cons]; omega, c₄, ?_, hst₄, ?_, ?_, ?_, hcnt₄, hcp₄,
      ?_, ?_, ?_⟩
    · exact (((h1.trans h2).trans hr₃).trans hr₄).cast_out (by simp)
    · exact (((hu₁.trans hu₂).trans hu₃).trans hu₄).mono (by simp) (by simp)
    · rw [hsrc₄, hsrc₃, hu₂.tapes (d := src) (by simp [hsb]), hsrc₁]
    · rw [hsrcp₄, hsrcp₃, hu₂.pos (d := src) (by simp [hsb]), hsrcp₁]
      simp only [Data.size_cons]; push_cast; ring
    · have e : r - (Data.cons a b).size = r - 1 - a.size - b.size := by
        rw [Data.size_cons]; omega
      rw [e]; exact hbud₄
    · have e : r - (Data.cons a b).size = r - 1 - a.size - b.size := by
        rw [Data.size_cons]; omega
      rw [hbp₄, e]
    · rw [S_cons]
      refine (hde₁.trans (?_ : DstEff t c₁ c₄ (S a ++ S b))).cast (by simp)
      refine DstEff.trans ?_ hde₄
      refine ⟨?_, ?_, ?_⟩
      · rw [← hu₂.pos (d := t) (by simp [htb])]; exact hde₃.holds
      · intro q hq'
        rw [hde₃.outside q (by rw [hu₂.pos (d := t) (by simp [htb])]; exact hq'),
          hu₂.tapes (d := t) (by simp [htb])]
      · rw [hde₃.pos, hu₂.pos (d := t) (by simp [htb])]

/-- **`copyTree src (some t) true`** with a sufficient budget. -/
theorem exec_copyTree_charge {k : ProgId} {pc : Fin maxPc} {src t : WT}
    (hins : instrAt k pc = .copyTree src (some t) true) (hpc : pc.val + 1 < maxPc)
    (hst : src ≠ t) (hsc : src ≠ CNT) (htc : t ≠ CNT) (hsb : src ≠ BUD) (htb : t ≠ BUD) (v : Data)
    (c : Cfg input) (hq : c.state = at_ k pc) (hcnt : Unary (c.workTapes CNT) 0)
    (hcp : c.workTapePos CNT = 0) {r : ℕ} (hbud : Unary (c.workTapes BUD) r)
    (hbp : c.workTapePos BUD = r) (hr : v.size ≤ r)
    (hsrc : Holds (c.workTapes src) (c.workTapePos src) (S v)) :
    ∃ n ≤ 4 * v.size + 1, ∃ c', Reach c n c' [] ∧ c'.state = next_ k pc hpc ∧
      Untouched c c' [] [src, CNT, t, BUD] ∧
      c'.workTapes src = c.workTapes src ∧ c'.workTapePos src = c.workTapePos src + v.size ∧
      Unary (c'.workTapes CNT) 0 ∧ c'.workTapePos CNT = 0 ∧
      Unary (c'.workTapes BUD) (r - v.size) ∧ c'.workTapePos BUD = ((r - v.size : ℕ) : ℤ) ∧
      DstEff t c c' (S v) := by
  have hcb : CNT ≠ BUD := by decide
  obtain ⟨c₁, hr₁, hs₁, hu₁, hcnt₁, hcp₁⟩ := copyTree_start hins c hq hcnt hcp
  obtain ⟨n, hn, c', hr', hst', hu, hsrc', hsrcp', hcnt', hcp', hbud', hbp', hde⟩ :=
    copyTree_scan_charge hins hpc hst hsc htc hsb htb v c₁ 1 r hs₁ le_rfl hcnt₁ (by simp [hcp₁])
      (by rw [hu₁.tapes (d := BUD) (by decide)]; exact hbud)
      (by rw [hu₁.pos (d := BUD) (by decide)]; exact hbp) hr
      (by rw [hu₁.tapes (d := src) (by simp [hsc]), hu₁.pos (d := src) (by simp [hsc])]; exact hsrc)
  refine ⟨1 + n, by omega, c', (hr₁.trans hr').cast_out (by simp), by simpa [scanExit] using hst',
    (hu₁.trans hu).mono (by simp) (by simp), ?_, ?_, by simpa using hcnt', by simpa using hcp',
    hbud', hbp', ?_⟩
  · rw [hsrc', hu₁.tapes (d := src) (by simp [hsc])]
  · rw [hsrcp', hu₁.pos (d := src) (by simp [hsc])]
  · refine ⟨?_, ?_, ?_⟩
    · rw [← hu₁.pos (d := t) (by simp [htc])]; exact hde.holds
    · intro q hq'
      rw [hde.outside q (by rw [hu₁.pos (d := t) (by simp [htc])]; exact hq'),
        hu₁.tapes (d := t) (by simp [htc])]
    · rw [hde.pos, hu₁.pos (d := t) (by simp [htc])]


/-- The scan of the charged copy over `S(v)` with a budget `r < |v|` halts silently. -/
theorem copyTree_scan_fail {k : ProgId} {pc : Fin maxPc} {src t : WT}
    (hins : instrAt k pc = .copyTree src (some t) true) (hpc : pc.val + 1 < maxPc)
    (hst : src ≠ t) (hsc : src ≠ CNT) (htc : t ≠ CNT) (hsb : src ≠ BUD) (htb : t ≠ BUD) (v : Data) :
    ∀ (c : Cfg input) (d r : ℕ), c.state = some ⟨k, pc, p1⟩ → 1 ≤ d →
      Unary (c.workTapes CNT) d → c.workTapePos CNT = d →
      Unary (c.workTapes BUD) r → c.workTapePos BUD = r → r < v.size →
      Holds (c.workTapes src) (c.workTapePos src) (S v) →
    HaltsIn c (4 * v.size) := by
  have hcb : CNT ≠ BUD := by decide
  induction v with
  | nil =>
    intro c d r hq hd hcnt hcp hbud hbp hr hsrc
    simp only [Data.size_nil] at hr
    have hr0 : r = 0 := by omega
    subst hr0
    have hread : c.workTapes src (c.workTapePos src) = some .zero := by
      simpa using hsrc.head
    have h1 := step_instr hq hins
    simp only [execInstr, workTapeSymbols_eq, hread, if_true, Act.mw_out, Act.ww_out, Act.base_out,
      Option.toList_none, Act.mw_next, Act.ww_next, Act.base_next, resolve_stay] at h1
    set c₁ := applyAct ((((((Act.base (.stay p2)).mw src 1).mw CNT (-1)).mw BUD (-1)).ww t
      (some .zero)).mw t 1) (some ⟨k, pc, p2⟩) c with hc₁
    have hbud₁ : c₁.workTapes BUD = c.workTapes BUD := by
      rw [hc₁, applyAct_workTapes_of_none _ _ _ BUD (by
        simp [Act.mw_works_of_ne _ htb.symm, Act.ww_works_of_ne _ htb.symm,
          Act.mw_works_of_ne _ hsb.symm, Act.mw_works_of_ne _ hcb.symm])]
    have hbread : c₁.workTapes BUD (c₁.workTapePos BUD) = none := by
      rw [hbud₁, Unary.zero_iff.mp hbud]
    have h2 := step_instr (c := c₁) (k := k) (pc := pc) (ph := p2) (by simp [hc₁]) hins
    simp only [execInstr, workTapeSymbols_eq, hbread, if_true, Act.base_out, Option.toList_none,
      Act.base_next, resolve_halt] at h2
    exact (HaltsIn.of_reach ((h1.trans h2).cast_out (by simp)) rfl).mono (by simp)
  | cons a b iha ihb =>
    intro c d r hq hd hcnt hcp hbud hbp hr hsrc
    simp only [Data.size_cons] at hr
    rw [S_cons] at hsrc
    have hread : c.workTapes src (c.workTapePos src) = some .one := hsrc.head
    -- step 1: the `1`
    have h1 := step_instr hq hins
    simp only [execInstr, workTapeSymbols_eq, hread, if_true, Act.mw_out, Act.ww_out, Act.base_out,
      Option.toList_none, Act.mw_next, Act.ww_next, Act.base_next, resolve_stay] at h1
    set c₁ := applyAct (((((((Act.base (.stay p4)).mw src 1).ww CNT (some .one)).mw CNT 1).mw BUD
      (-1)).ww t (some .one)).mw t 1) (some ⟨k, pc, p4⟩) c with hc₁
    have hu₁ : Untouched c c₁ [] [src, CNT, t, BUD] :=
      untouched_applyAct ⟨fun j _ => rfl, fun d hd => by
        have h1 : d ≠ src := fun e => hd (by simp [e])
        have h2 : d ≠ CNT := fun e => hd (by simp [e])
        have h3 : d ≠ t := fun e => hd (by simp [e])
        have h4 : d ≠ BUD := fun e => hd (by simp [e])
        simp [Act.mw_works_of_ne _ h1, Act.mw_works_of_ne _ h2, Act.mw_works_of_ne _ h3,
          Act.mw_works_of_ne _ h4, Act.ww_works_of_ne _ h3, Act.ww_works_of_ne _ h2]⟩ _ _
    have hsrc₁ : c₁.workTapes src = c.workTapes src := by
      rw [hc₁, applyAct_workTapes_of_none _ _ _ src (by
        simp [Act.mw_works_of_ne _ hst, Act.ww_works_of_ne _ hst, Act.mw_works_of_ne _ hsc,
          Act.ww_works_of_ne _ hsc, Act.mw_works_of_ne _ hsb])]
    have hsrcp₁ : c₁.workTapePos src = c.workTapePos src + 1 := by
      simp [hc₁, Act.mw_works_of_ne _ hst, Act.ww_works_of_ne _ hst, Act.mw_works_of_ne _ hsc,
        Act.ww_works_of_ne _ hsc, Act.mw_works_of_ne _ hsb]
    have hcnt₁ : Unary (c₁.workTapes CNT) (d + 1) := by
      rw [hc₁, applyAct_workTapes_of_some _ _ _ CNT (s := some .one) (by
        simp [Act.mw_works_of_ne _ htc.symm, Act.ww_works_of_ne _ htc.symm,
          Act.mw_works_of_ne _ hcb]), hcp]
      exact hcnt.push
    have hcp₁ : c₁.workTapePos CNT = d + 1 := by
      simp [hc₁, Act.mw_works_of_ne _ htc.symm, Act.ww_works_of_ne _ htc.symm,
        Act.mw_works_of_ne _ hcb, hcp]
    have hbud₁ : c₁.workTapes BUD = c.workTapes BUD := by
      rw [hc₁, applyAct_workTapes_of_none _ _ _ BUD (by
        simp [Act.mw_works_of_ne _ htb.symm, Act.ww_works_of_ne _ htb.symm,
          Act.mw_works_of_ne _ hsb.symm, Act.mw_works_of_ne _ hcb.symm,
          Act.ww_works_of_ne _ hcb.symm])]
    -- step 2: the budget check
    have h2 := step_instr (c := c₁) (k := k) (pc := pc) (ph := p4) (by simp [hc₁]) hins
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · -- no budget: halt
      subst hr0
      have hbread : c₁.workTapes BUD (c₁.workTapePos BUD) = none := by
        rw [hbud₁, Unary.zero_iff.mp hbud]
      simp only [execInstr, workTapeSymbols_eq, hbread, Act.base_out, Option.toList_none,
        Act.base_next, resolve_halt] at h2
      exact (HaltsIn.of_reach ((h1.trans h2).cast_out (by simp)) rfl).mono (by
        rw [Data.size_cons]; omega)
    have hbp₁ : c₁.workTapePos BUD = ((r - 1 : ℕ) : ℤ) := by
      simp [hc₁, Act.mw_works_of_ne _ htb.symm, Act.ww_works_of_ne _ htb.symm,
        Act.mw_works_of_ne _ hsb.symm, Act.mw_works_of_ne _ hcb.symm, Act.ww_works_of_ne _ hcb.symm,
        hbp]
      omega
    have hbread : c₁.workTapes BUD (c₁.workTapePos BUD) = some .one := by
      rw [hbud₁, hbp₁, hbud.cell]; rw [if_pos]; omega
    simp only [execInstr, workTapeSymbols_eq, hbread, Act.ww_out, Act.base_out, Option.toList_none,
      Act.ww_next, Act.base_next, resolve_stay] at h2
    set c₂ := applyAct ((Act.base (.stay p1)).ww BUD none) (some ⟨k, pc, p1⟩) c₁ with hc₂
    have hu₂ : Untouched c₁ c₂ [] [BUD] :=
      untouched_applyAct ⟨fun j _ => rfl, fun d hd => by
        have h4 : d ≠ BUD := by simpa using hd
        simp [Act.ww_works_of_ne _ h4]⟩ _ _
    have hbud₂ : Unary (c₂.workTapes BUD) (r - 1) := by
      rw [hc₂, applyAct_workTapes_of_some _ _ _ BUD (s := none) (by simp), hbud₁, hbp₁]
      have := hbud
      rw [show r = r - 1 + 1 by omega] at this
      exact this.pop
    have hbp₂ : c₂.workTapePos BUD = ((r - 1 : ℕ) : ℤ) := by simp [hc₂, hbp₁]
    have hsrc₂ : Holds (c₂.workTapes src) (c₂.workTapePos src) (S a ++ S b) := by
      rw [hu₂.tapes (d := src) (by simp [hsb]), hu₂.pos (d := src) (by simp [hsb]), hsrc₁, hsrcp₁]
      exact hsrc.tail
    have hs₂ : c₂.state = some ⟨k, pc, p1⟩ := by simp [hc₂]
    have hcnt₂ : Unary (c₂.workTapes CNT) (d + 1) := by
      rw [hu₂.tapes (d := CNT) (by simp [hcb])]; exact hcnt₁
    have hcp₂ : c₂.workTapePos CNT = ((d + 1 : ℕ) : ℤ) := by
      rw [hu₂.pos (d := CNT) (by simp [hcb]), hcp₁]; push_cast; ring
    have h12 : Reach c 2 c₂ [] := (h1.trans h2).cast_out (by simp)
    rcases Nat.lt_or_ge (r - 1) a.size with hra | hra
    · -- the left subtree exhausts the budget
      have := iha c₂ (d + 1) (r - 1) hs₂ (by omega) hcnt₂ hcp₂ hbud₂ hbp₂ hra hsrc₂.of_append_left
      exact (HaltsIn.after h12 this).mono (by rw [Data.size_cons]; omega)
    · -- the left subtree goes through; the right one exhausts the budget
      obtain ⟨na, hna, c₃, hr₃, hst₃, hu₃, hsrc₃, hsrcp₃, hcnt₃, hcp₃, hbud₃, hbp₃, hde₃⟩ :=
        copyTree_scan_charge hins hpc hst hsc htc hsb htb a c₂ (d + 1) (r - 1) hs₂ (by omega)
          hcnt₂ hcp₂ hbud₂ hbp₂ hra hsrc₂.of_append_left
      have hst₃' : c₃.state = some ⟨k, pc, p1⟩ := by
        rw [hst₃, scanExit, if_neg (by omega)]
      have hsrc₃' : Holds (c₃.workTapes src) (c₃.workTapePos src) (S b) := by
        rw [hsrc₃, hsrcp₃]
        have := hsrc₂.of_append_right
        rw [length_S] at this
        convert this using 1
      have := ihb c₃ d (r - 1 - a.size) hst₃' hd (by simpa using hcnt₃) (by rw [hcp₃]; simp)
        hbud₃ hbp₃ (by omega) hsrc₃'
      exact (HaltsIn.after ((h12.trans hr₃).cast_out (by simp)) this).mono (by rw [Data.size_cons]; omega)

/-- **`copyTree src (some t) true`** with an insufficient budget halts silently. -/
theorem exec_copyTree_charge_fail {k : ProgId} {pc : Fin maxPc} {src t : WT}
    (hins : instrAt k pc = .copyTree src (some t) true) (hpc : pc.val + 1 < maxPc)
    (hst : src ≠ t) (hsc : src ≠ CNT) (htc : t ≠ CNT) (hsb : src ≠ BUD) (htb : t ≠ BUD) (v : Data)
    (c : Cfg input) (hq : c.state = at_ k pc) (hcnt : Unary (c.workTapes CNT) 0)
    (hcp : c.workTapePos CNT = 0) {r : ℕ} (hbud : Unary (c.workTapes BUD) r)
    (hbp : c.workTapePos BUD = r) (hr : r < v.size)
    (hsrc : Holds (c.workTapes src) (c.workTapePos src) (S v)) :
    HaltsIn c (4 * v.size + 1) := by
  obtain ⟨c₁, hr₁, hs₁, hu₁, hcnt₁, hcp₁⟩ := copyTree_start hins c hq hcnt hcp
  have := copyTree_scan_fail hins hpc hst hsc htc hsb htb v c₁ 1 r hs₁ le_rfl hcnt₁ (by simp [hcp₁])
    (by rw [hu₁.tapes (d := BUD) (by decide)]; exact hbud)
    (by rw [hu₁.pos (d := BUD) (by decide)]; exact hbp) hr
    (by rw [hu₁.tapes (d := src) (by simp [hsc]), hu₁.pos (d := src) (by simp [hsc])]; exact hsrc)
  rw [Nat.add_comm]
  exact HaltsIn.after hr₁ this

end MIPRE.TM.Interp

end

/- MIPRE.TM.Interp.InputRoutines -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The input-tape routines

`copyUnary`, `copyInputBits`, `checkLen` and `buildAnswer` read an input tape from its
head to the blank after the input, writing on a work tape; their specifications are by
induction on the remaining suffix of the input.
-/

namespace MIPRE.TM.Interp

open Turing MultiInputTM Phase MIPRE.Cost
open MultiTapeTM (moveInputPos)

variable {input : Fin 7 → List Sym}

/-- The effect of writing `l` at the head of `t` (as in `CopyTree.lean`). -/
structure WEff (t : WT) (c c' : Cfg input) (l : List Sym) : Prop where
  holds : Holds (c'.workTapes t) (c.workTapePos t) l
  outside : ∀ q, (q < c.workTapePos t ∨ c.workTapePos t + l.length ≤ q) →
    c'.workTapes t q = c.workTapes t q
  pos : c'.workTapePos t = c.workTapePos t + l.length

theorem WEff.trans {t : WT} {c c' c'' : Cfg input} {l l' : List Sym} (h : WEff t c c' l)
    (h' : WEff t c' c'' l') : WEff t c c'' (l ++ l') where
  holds := by
    refine Holds.append ?_ ?_
    · exact h.holds.congr fun q hq1 hq2 => h'.outside q (Or.inl (by rw [h.pos]; omega))
    · rw [← h.pos]; exact h'.holds
  outside q hq := by
    simp only [List.length_append, Nat.cast_add] at hq
    rw [h'.outside q (by rw [h.pos]; omega), h.outside q (by omega)]
  pos := by rw [h'.pos, h.pos, List.length_append]; push_cast; ring

theorem WEff.cast {t : WT} {c c' : Cfg input} {l l' : List Sym} (h : WEff t c c' l)
    (e : l = l') : WEff t c c' l' := e ▸ h

theorem moveInputPos_val_one {n : ℕ} (p : Fin (n + 2)) (h : (p : ℕ) < n + 1) :
    (moveInputPos p 1 : ℕ) = p + 1 := moveInputPos_val_pos p h

theorem WEff.nil {t : WT} {c c' : Cfg input} (htape : c'.workTapes t = c.workTapes t)
    (hpos : c'.workTapePos t = c.workTapePos t) : WEff t c c' [] where
  holds := by simp
  outside q _ := by rw [htape]
  pos := by simp [hpos]

theorem WEff.single {t : WT} {c c' : Cfg input} {s : Sym}
    (htape : c'.workTapes t = Function.update (c.workTapes t) (c.workTapePos t) (some s))
    (hpos : c'.workTapePos t = c.workTapePos t + 1) : WEff t c c' [s] where
  holds := by rw [htape]; exact holds_update_self _ _ _
  outside q hq := by
    rw [htape, Function.update_of_ne]
    simp only [List.length_singleton, Nat.cast_one] at hq
    omega
  pos := by simp [hpos]

/-! ## `copyUnary` -/

/-- From position `q + 1` of input `j`: one `1` per remaining symbol. -/
theorem exec_copyUnary {k : ProgId} {pc : Fin maxPc} {j : IT} {dst : WT}
    (hins : instrAt k pc = .copyUnary j dst) (hpc : pc.val + 1 < maxPc) (m : ℕ) :
    ∀ (c : Cfg input) (q : ℕ), c.state = at_ k pc → (c.inputPos j : ℕ) = q + 1 →
      (input j).length = q + m →
    ∃ c', Reach c (m + 1) c' [] ∧ c'.state = next_ k pc hpc ∧ Untouched c c' [j] [dst] ∧
      (c'.inputPos j : ℕ) = (input j).length + 1 ∧ WEff dst c c' (List.replicate m .one) := by
  induction m with
  | zero =>
    intro c q hq hpos hlen
    have h := step_instr hq hins
    simp only [execInstr, inputSymbol_end c j (by omega), Act.base_out, Option.toList_none,
      Act.base_next] at h
    refine ⟨_, h, by simp [resolve_adv k pc hpc], untouched_applyAct ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _ _,
      by simp; omega, WEff.nil ?_ ?_⟩
    · rw [applyAct_workTapes_of_none _ _ _ dst (by simp)]
    · simp
  | succ m ih =>
    intro c q hq hpos hlen
    have h := step_instr hq hins
    simp only [execInstr, inputSymbol_of_lt c j hpos (by omega), Act.mi_out, Act.mw_out, Act.ww_out,
      Act.base_out, Option.toList_none, Act.mi_next, Act.mw_next, Act.ww_next, Act.base_next,
      resolve_stay] at h
    set c₁ := applyAct ((((Act.base (.stay p0)).ww dst (some .one)).mw dst 1).mi j 1)
      (some ⟨k, pc, p0⟩) c with hc₁
    have hu : Untouched c c₁ [j] [dst] :=
      untouched_applyAct ⟨fun j' hj => by
        have : j' ≠ j := by simpa using hj
        simp [Act.mi, Function.update_of_ne this], fun d hd => by
        have : d ≠ dst := by simpa using hd
        simp [Act.mw_works_of_ne _ this, Act.ww_works_of_ne _ this]⟩ _ _
    have hpos₁ : (c₁.inputPos j : ℕ) = (q + 1) + 1 := by
      simp only [hc₁, applyAct_inputPos, Act.mi_inMoves, Function.update_self]
      rw [moveInputPos_val_one (c.inputPos j) (by omega), hpos]
    have hw : WEff dst c c₁ [.one] := WEff.single
      (by rw [hc₁, applyAct_workTapes_of_some _ _ _ dst (s := some .one) (by simp)])
      (by simp [hc₁])
    obtain ⟨c', hr, hst, hu', hpos', hw'⟩ := ih c₁ (q + 1) (by simp [hc₁]) hpos₁ (by omega)
    refine ⟨c', ((h.trans hr).cast_n (by omega)).cast_out (List.nil_append _), hst,
      (hu.trans hu').mono (by simp) (by simp), hpos', ?_⟩
    exact (hw.trans hw').cast (by simp [List.replicate_succ])

/-! ## `copyInputBits` -/

/-- From position `q + 1` of input `j`: the remaining symbols. -/
theorem exec_copyInputBits {k : ProgId} {pc : Fin maxPc} {j : IT} {dst : WT}
    (hins : instrAt k pc = .copyInputBits j dst) (hpc : pc.val + 1 < maxPc) (m : ℕ) :
    ∀ (c : Cfg input) (q : ℕ), c.state = at_ k pc → (c.inputPos j : ℕ) = q + 1 →
      (input j).length = q + m →
    ∃ c', Reach c (m + 1) c' [] ∧ c'.state = next_ k pc hpc ∧ Untouched c c' [j] [dst] ∧
      (c'.inputPos j : ℕ) = (input j).length + 1 ∧ WEff dst c c' ((input j).drop q) := by
  induction m with
  | zero =>
    intro c q hq hpos hlen
    have h := step_instr hq hins
    simp only [execInstr, inputSymbol_end c j (by omega), Act.base_out, Option.toList_none,
      Act.base_next] at h
    refine ⟨_, h, by simp [resolve_adv k pc hpc], untouched_applyAct ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _ _,
      by simp; omega, ?_⟩
    rw [List.drop_of_length_le (by omega)]
    refine WEff.nil ?_ ?_
    · rw [applyAct_workTapes_of_none _ _ _ dst (by simp)]
    · simp
  | succ m ih =>
    intro c q hq hpos hlen
    have h := step_instr hq hins
    simp only [execInstr, inputSymbol_of_lt c j hpos (by omega), Act.mi_out, Act.mw_out, Act.ww_out,
      Act.base_out, Option.toList_none, Act.mi_next, Act.mw_next, Act.ww_next, Act.base_next,
      resolve_stay] at h
    set c₁ := applyAct ((((Act.base (.stay p0)).ww dst (some (input j)[q])).mw dst 1).mi j 1)
      (some ⟨k, pc, p0⟩) c with hc₁
    have hu : Untouched c c₁ [j] [dst] :=
      untouched_applyAct ⟨fun j' hj => by
        have : j' ≠ j := by simpa using hj
        simp [Act.mi, Function.update_of_ne this], fun d hd => by
        have : d ≠ dst := by simpa using hd
        simp [Act.mw_works_of_ne _ this, Act.ww_works_of_ne _ this]⟩ _ _
    have hpos₁ : (c₁.inputPos j : ℕ) = (q + 1) + 1 := by
      simp only [hc₁, applyAct_inputPos, Act.mi_inMoves, Function.update_self]
      rw [moveInputPos_val_one (c.inputPos j) (by omega), hpos]
    have hw : WEff dst c c₁ [(input j)[q]] := WEff.single
      (by rw [hc₁, applyAct_workTapes_of_some _ _ _ dst (s := some (input j)[q]) (by simp)])
      (by simp [hc₁])
    obtain ⟨c', hr, hst, hu', hpos', hw'⟩ := ih c₁ (q + 1) (by simp [hc₁]) hpos₁ (by omega)
    refine ⟨c', ((h.trans hr).cast_n (by omega)).cast_out (List.nil_append _), hst,
      (hu.trans hu').mono (by simp) (by simp), hpos', ?_⟩
    rw [List.drop_eq_getElem_cons (by omega)]
    exact (hw.trans hw').cast (by simp)

/-! ## `checkLen` -/

/-- From position `q + 1` on both `j` and `ref`, with `|j| - q ≤ |ref| - q`: both heads advance
to the end of `j`. -/
theorem exec_checkLen {k : ProgId} {pc : Fin maxPc} {j ref : IT}
    (hins : instrAt k pc = .checkLen j ref) (hpc : pc.val + 1 < maxPc) (hjr : j ≠ ref) (m : ℕ) :
    ∀ (c : Cfg input) (q : ℕ), c.state = at_ k pc → (c.inputPos j : ℕ) = q + 1 →
      (c.inputPos ref : ℕ) = q + 1 → (input j).length = q + m → q + m ≤ (input ref).length →
    ∃ c', Reach c (m + 1) c' [] ∧ c'.state = next_ k pc hpc ∧ Untouched c c' [j, ref] [] ∧
      (c'.inputPos j : ℕ) = (input j).length + 1 ∧ (c'.inputPos ref : ℕ) = (input j).length + 1 := by
  induction m with
  | zero =>
    intro c q hq hpj hpr hlen _
    have h := step_instr hq hins
    simp only [execInstr, inputSymbol_end c j (by omega), Act.base_out, Option.toList_none,
      Act.base_next] at h
    refine ⟨_, h, by simp [resolve_adv k pc hpc], untouched_applyAct ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _ _,
      by simp; omega, by simp; omega⟩
  | succ m ih =>
    intro c q hq hpj hpr hlen hle
    have h := step_instr hq hins
    simp only [execInstr, inputSymbol_of_lt c j hpj (by omega), inputSymbol_of_lt c ref hpr (by omega),
      Act.mi_out, Act.base_out, Option.toList_none, Act.mi_next, Act.base_next, resolve_stay] at h
    set c₁ := applyAct (((Act.base (.stay p0)).mi j 1).mi ref 1) (some ⟨k, pc, p0⟩) c with hc₁
    have hu : Untouched c c₁ [j, ref] [] :=
      untouched_applyAct ⟨fun j' hj => by
        have h1 : j' ≠ j := fun e => hj (by simp [e])
        have h2 : j' ≠ ref := fun e => hj (by simp [e])
        simp [Act.mi, Function.update_of_ne h1, Function.update_of_ne h2], fun d _ => rfl⟩ _ _
    have hpj₁ : (c₁.inputPos j : ℕ) = (q + 1) + 1 := by
      simp only [hc₁, applyAct_inputPos, Act.mi_inMoves, Function.update_of_ne hjr,
        Function.update_self]
      rw [moveInputPos_val_one (c.inputPos j) (by omega), hpj]
    have hpr₁ : (c₁.inputPos ref : ℕ) = (q + 1) + 1 := by
      simp only [hc₁, applyAct_inputPos, Act.mi_inMoves, Function.update_self]
      rw [moveInputPos_val_one (c.inputPos ref) (by omega), hpr]
    obtain ⟨c', hr, hst, hu', hpj', hpr'⟩ := ih c₁ (q + 1) (by simp [hc₁]) hpj₁ hpr₁ (by omega) (by omega)
    exact ⟨c', ((h.trans hr).cast_n (by omega)).cast_out (List.nil_append _), hst,
      (hu.trans hu').mono (by simp) (by simp), hpj', hpr'⟩

/-! ## `buildAnswer` -/

/-- The bit of an input symbol. -/
def boolOf : Sym → Bool
  | .one => true
  | _ => false

/-- The written form of an answer suffix: `S(encode (l.map boolOf))`. -/
def answerBits (l : List Sym) : List Sym := S (Data.ofList Data.ofBool (l.map boolOf))

theorem answerBits_nil : answerBits [] = [.zero] := rfl

theorem answerBits_zero (l : List Sym) : answerBits (.zero :: l) = .one :: .zero :: answerBits l := by
  simp [answerBits, Data.ofList, boolOf, Data.ofBool, S_cons]

theorem answerBits_one (l : List Sym) :
    answerBits (.one :: l) = .one :: .one :: .zero :: .zero :: answerBits l := by
  simp [answerBits, Data.ofList, boolOf, Data.ofBool, S_cons]

/-- From position `q + 1` of a bit input `j`: `S(encode)` of the remaining bits. -/
theorem exec_buildAnswer {k : ProgId} {pc : Fin maxPc} {j : IT} {dst : WT}
    (hins : instrAt k pc = .buildAnswer j dst) (hpc : pc.val + 1 < maxPc)
    (hbits : ∀ s ∈ input j, s = .zero ∨ s = .one) (m : ℕ) :
    ∀ (c : Cfg input) (q : ℕ), c.state = at_ k pc → (c.inputPos j : ℕ) = q + 1 →
      (input j).length = q + m →
    ∃ n ≤ 4 * m + 1, ∃ c', Reach c n c' [] ∧ c'.state = next_ k pc hpc ∧ Untouched c c' [j] [dst] ∧
      (c'.inputPos j : ℕ) = (input j).length + 1 ∧ WEff dst c c' (answerBits ((input j).drop q)) := by
  induction m with
  | zero =>
    intro c q hq hpos hlen
    have h := step_instr hq hins
    simp only [execInstr, inputSymbol_end c j (by omega), Act.mw_out, Act.ww_out, Act.base_out,
      Option.toList_none, Act.mw_next, Act.ww_next, Act.base_next] at h
    refine ⟨1, by omega, _, h, by simp [resolve_adv k pc hpc], ?_, by simp; omega, ?_⟩
    · exact untouched_applyAct ⟨fun _ _ => rfl, fun d hd => by
        have : d ≠ dst := by simpa using hd
        simp [Act.mw_works_of_ne _ this, Act.ww_works_of_ne _ this]⟩ _ _
    · rw [List.drop_of_length_le (by omega), answerBits_nil]
      exact WEff.single (by rw [applyAct_workTapes_of_some _ _ _ dst (s := some .zero) (by simp)])
        (by simp)
  | succ m ih =>
    intro c q hq hpos hlen
    have hmem : (input j)[q] ∈ input j := List.getElem_mem (by omega)
    -- a helper: a write step at phase `ph` moving to phase `ph'`, with or without an input move
    have wstep : ∀ (c₀ : Cfg input) (ph ph' : Phase) (s : Sym) (mv : Bool),
        c₀.state = some ⟨k, pc, ph⟩ →
        execInstr (.buildAnswer j dst) ph c₀.inputSymbols c₀.workTapeSymbols =
          (if mv then (((Act.base (.stay ph')).ww dst (some s)).mw dst 1).mi j 1
            else ((Act.base (.stay ph')).ww dst (some s)).mw dst 1) →
        ∃ c₁, Reach c₀ 1 c₁ [] ∧ c₁.state = some ⟨k, pc, ph'⟩ ∧ Untouched c₀ c₁ [j] [dst] ∧
          WEff dst c₀ c₁ [s] ∧
          c₁.inputPos j = moveInputPos (c₀.inputPos j) (if mv then 1 else 0) := by
      intro c₀ ph ph' s mv hq₀ hact
      have h := step_instr hq₀ hins
      rw [hact] at h
      cases mv
      · simp only [if_false, Act.mw_out, Act.ww_out, Act.base_out, Option.toList_none,
          Act.mw_next, Act.ww_next, Act.base_next, resolve_stay] at h
        refine ⟨_, h, rfl, ?_, WEff.single ?_ (by simp), ?_⟩
        · exact untouched_applyAct ⟨fun _ _ => rfl, fun d hd => by
            have : d ≠ dst := by simpa using hd
            simp [Act.mw_works_of_ne _ this, Act.ww_works_of_ne _ this]⟩ _ _
        · rw [applyAct_workTapes_of_some _ _ _ dst (s := some s) (by simp)]
        · simp
      · simp only [if_true, Act.mi_out, Act.mw_out, Act.ww_out, Act.base_out, Option.toList_none,
          Act.mi_next, Act.mw_next, Act.ww_next, Act.base_next, resolve_stay] at h
        refine ⟨_, h, rfl, ?_, WEff.single ?_ (by simp), ?_⟩
        · exact untouched_applyAct ⟨fun j' hj => by
            have : j' ≠ j := by simpa using hj
            simp [Act.mi, Function.update_of_ne this], fun d hd => by
            have : d ≠ dst := by simpa using hd
            simp [Act.mw_works_of_ne _ this, Act.ww_works_of_ne _ this]⟩ _ _
        · rw [applyAct_workTapes_of_some _ _ _ dst (s := some s) (by simp)]
        · simp [Act.mi]
    rcases hbits _ hmem with h0 | h1
    · -- a `0`: write `1 0`
      obtain ⟨c₁, hr₁, hs₁, hu₁, hw₁, hp₁⟩ := wstep c p0 p1 .one false hq (by
        simp only [execInstr, inputSymbol_of_lt c j hpos (by omega), h0]; rfl)
      have hpos₁ : (c₁.inputPos j : ℕ) = q + 1 := by rw [hp₁]; simp [hpos]
      obtain ⟨c₂, hr₂, hs₂, hu₂, hw₂, hp₂⟩ := wstep c₁ p1 p0 .zero true hs₁ (by
        simp only [execInstr]; rfl)
      have hpos₂ : (c₂.inputPos j : ℕ) = (q + 1) + 1 := by
        rw [hp₂]; simp only [if_true]; rw [moveInputPos_val_one (c₁.inputPos j) (by omega), hpos₁]
      obtain ⟨n, hn, c', hr, hst, hu', hpos', hw'⟩ := ih c₂ (q + 1) hs₂ hpos₂ (by omega)
      refine ⟨n + 2, by omega, c', ?_, hst, ?_, hpos', ?_⟩
      · exact (((hr₁.trans hr₂).trans hr).cast_n (by omega)).cast_out (by simp)
      · exact ((hu₁.trans hu₂).trans hu').mono (by simp) (by simp)
      · rw [List.drop_eq_getElem_cons (by omega), h0, answerBits_zero]
        exact ((hw₁.trans hw₂).trans hw').cast (by simp)
    · -- a `1`: write `1 1 0 0`
      obtain ⟨c₁, hr₁, hs₁, hu₁, hw₁, hp₁⟩ := wstep c p0 p2 .one false hq (by
        simp only [execInstr, inputSymbol_of_lt c j hpos (by omega), h1]; rfl)
      have hpos₁ : (c₁.inputPos j : ℕ) = q + 1 := by rw [hp₁]; simp [hpos]
      obtain ⟨c₂, hr₂, hs₂, hu₂, hw₂, hp₂⟩ := wstep c₁ p2 p3 .one false hs₁ (by
        simp only [execInstr]; rfl)
      have hpos₂ : (c₂.inputPos j : ℕ) = q + 1 := by rw [hp₂]; simp [hpos₁]
      obtain ⟨c₃, hr₃, hs₃, hu₃, hw₃, hp₃⟩ := wstep c₂ p3 p4 .zero false hs₂ (by
        simp only [execInstr]; rfl)
      have hpos₃ : (c₃.inputPos j : ℕ) = q + 1 := by rw [hp₃]; simp [hpos₂]
      obtain ⟨c₄, hr₄, hs₄, hu₄, hw₄, hp₄⟩ := wstep c₃ p4 p0 .zero true hs₃ (by
        simp only [execInstr]; rfl)
      have hpos₄ : (c₄.inputPos j : ℕ) = (q + 1) + 1 := by
        rw [hp₄]; simp only [if_true]; rw [moveInputPos_val_one (c₃.inputPos j) (by omega), hpos₃]
      obtain ⟨n, hn, c', hr, hst, hu', hpos', hw'⟩ := ih c₄ (q + 1) hs₄ hpos₄ (by omega)
      refine ⟨n + 4, by omega, c', ?_, hst, ?_, hpos', ?_⟩
      · exact (((((hr₁.trans hr₂).trans hr₃).trans hr₄).trans hr).cast_n (by omega)).cast_out
          (by simp)
      · exact ((((hu₁.trans hu₂).trans hu₃).trans hu₄).trans hu').mono (by simp) (by simp)
      · rw [List.drop_eq_getElem_cons (by omega), h1, answerBits_one]
        exact ((((hw₁.trans hw₂).trans hw₃).trans hw₄).trans hw').cast (by simp)

end MIPRE.TM.Interp

end

/- MIPRE.TM.Interp.Desc -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Tape descriptions

A work tape is described by the list it holds from cell `0` (blank elsewhere) and its head
position; a configuration by its control and the six descriptions (`Desc`). Every routine
becomes a transformation of descriptions (`D_write`, `D_copyTree`, …), so that the
correctness of a step of the evaluation machine is a chain of such transformations followed
by list algebra (`overwrite`).
-/

namespace MIPRE.TM.Interp

open Turing MultiInputTM Phase MIPRE.Cost

variable {input : Fin 7 → List Sym}

/-! ## One tape -/

/-- A tape holding exactly `l` from cell `0`, its head at cell `p`. -/
@[ext] structure TapeSt where
  l : List Sym
  p : ℕ

/-- The tape `τ` with head `pos` is as described by `s`. -/
def TapeIs (τ : Tape) (pos : ℤ) (s : TapeSt) : Prop :=
  Holds τ 0 s.l ∧ (∀ q : ℤ, q < 0 → τ q = none) ∧ (∀ q : ℤ, (s.l.length : ℤ) ≤ q → τ q = none) ∧
    pos = s.p

/-- Writing `w` over `l` from position `p` (no gap: `p ≤ l.length`). -/
def overwrite (l : List Sym) (p : ℕ) (w : List Sym) : List Sym :=
  l.take p ++ w ++ l.drop (p + w.length)

@[simp] theorem overwrite_zero (l w : List Sym) : overwrite l 0 w = w ++ l.drop w.length := by
  simp [overwrite]

theorem overwrite_append (a l w : List Sym) :
    overwrite (a ++ l) a.length w = a ++ w ++ l.drop w.length := by
  simp only [overwrite, List.take_left]
  rw [← List.drop_drop, List.drop_left]

theorem overwrite_append' (a l w : List Sym) {p : ℕ} (hp : p = a.length) :
    overwrite (a ++ l) p w = a ++ w ++ l.drop w.length := by
  subst hp; exact overwrite_append a l w

theorem overwrite_append_nil (a w : List Sym) {p : ℕ} (hp : p = a.length) :
    overwrite a p w = a ++ w := by
  have := overwrite_append' a [] w hp
  simpa using this

theorem length_overwrite {l : List Sym} {p : ℕ} (hp : p ≤ l.length) (w : List Sym) :
    (overwrite l p w).length = max l.length (p + w.length) := by
  simp [overwrite]; omega

@[simp] theorem overwrite_cons_succ (a : Sym) (l : List Sym) (p : ℕ) (w : List Sym) :
    overwrite (a :: l) (p + 1) w = a :: overwrite l p w := by
  simp only [overwrite, List.take_succ_cons, List.cons_append, List.cons.injEq, true_and]
  rw [show p + 1 + w.length = (p + w.length) + 1 by omega, List.drop_succ_cons]

namespace TapeIs

variable {τ : Tape} {pos : ℤ} {s : TapeSt}

theorem holds (h : TapeIs τ pos s) : Holds τ 0 s.l := h.1
theorem before (h : TapeIs τ pos s) (q : ℤ) (hq : q < 0) : τ q = none := h.2.1 q hq
theorem beyond (h : TapeIs τ pos s) (q : ℤ) (hq : (s.l.length : ℤ) ≤ q) : τ q = none := h.2.2.1 q hq
theorem pos_eq (h : TapeIs τ pos s) : pos = s.p := h.2.2.2

/-- The cell `n`. -/
theorem read (h : TapeIs τ pos s) (n : ℕ) : τ n = s.l[n]? := by
  by_cases hn : n < s.l.length
  · rw [List.getElem?_eq_getElem hn]
    have := h.holds n hn
    rwa [zero_add] at this
  · rw [List.getElem?_eq_none (by omega)]
    exact h.beyond n (by omega)

/-- The cell under the head. -/
theorem read_pos (h : TapeIs τ pos s) : τ pos = s.l[s.p]? := by
  rw [h.pos_eq]; exact h.read s.p

/-- A middle segment is held at its offset. -/
theorem holds_sub (h : TapeIs τ pos s) {l₁ l₂ l₃ : List Sym} (e : s.l = l₁ ++ l₂ ++ l₃) :
    Holds τ l₁.length l₂ := by
  have := h.holds
  rw [e] at this
  have := this.of_append_left.of_append_right
  rwa [zero_add] at this

/-- The tail from `n`. -/
theorem holds_drop (h : TapeIs τ pos s) (n : ℕ) : Holds τ n (s.l.drop n) := by
  have := h.holds
  rw [← List.take_append_drop n s.l] at this
  have := this.of_append_right
  by_cases hn : n ≤ s.l.length
  · rwa [zero_add, List.length_take, min_eq_left hn] at this
  · rw [List.drop_of_length_le (by omega)]; exact Holds.nil

theorem blank_after_drop (h : TapeIs τ pos s) (n : ℕ) :
    τ (n + (s.l.drop n).length) = none := by
  apply h.beyond
  simp only [List.length_drop]; omega

/-- Same tape, another head position. -/
theorem of_same {l : List Sym} {p : ℕ} (h : TapeIs τ pos ⟨l, p⟩) {τ' : Tape} {pos' : ℤ} {p' : ℕ}
    (hτ : τ' = τ) (hpos : pos' = p') : TapeIs τ' pos' ⟨l, p'⟩ :=
  ⟨hτ ▸ h.holds, fun q hq => hτ ▸ h.before q hq, fun q hq => hτ ▸ h.beyond q hq, hpos⟩

/-- `w` written from `p`, the rest as before. -/
theorem of_overwrite {l : List Sym} {p : ℕ} (h : TapeIs τ pos ⟨l, p⟩) (hp : p ≤ l.length)
    {τ' : Tape} {pos' : ℤ} {p' : ℕ} {w : List Sym} (hw : Holds τ' p w)
    (hout : ∀ q : ℤ, (q < p ∨ (p : ℤ) + w.length ≤ q) → τ' q = τ q) (hpos : pos' = p') :
    TapeIs τ' pos' ⟨overwrite l p w, p'⟩ := by
  have hh : Holds τ 0 l := h.holds
  have hbf : ∀ q : ℤ, q < 0 → τ q = none := h.before
  have hby : ∀ q : ℤ, (l.length : ℤ) ≤ q → τ q = none := h.beyond
  refine ⟨?_, ?_, ?_, hpos⟩
  · show Holds τ' 0 (l.take p ++ w ++ l.drop (p + w.length))
    refine Holds.append (Holds.append ?_ ?_) ?_
    · intro k hk
      rw [List.length_take] at hk
      rw [zero_add, hout k (Or.inl (by omega)), List.getElem_take]
      have := hh k (by omega)
      rwa [zero_add] at this
    · rw [zero_add, List.length_take, min_eq_left hp]; exact hw
    · intro k hk
      rw [List.length_drop] at hk
      rw [List.length_append, List.length_take, min_eq_left hp, List.getElem_drop]
      have := hh (p + w.length + k) (by omega)
      rw [zero_add] at this
      rw [hout _ (Or.inr (by push_cast; omega))]
      convert this using 2
      push_cast; ring
  · intro q hq
    rw [hout q (Or.inl (by omega))]
    exact hbf q hq
  · intro q hq
    show τ' q = none
    rw [length_overwrite hp] at hq
    rw [hout q (Or.inr (by push_cast at hq ⊢; omega))]
    exact hby q (by push_cast at hq ⊢; omega)

/-- Erased from `n` to the end. -/
theorem of_truncate {l : List Sym} {p : ℕ} (h : TapeIs τ pos ⟨l, p⟩) {n : ℕ} (hn : n ≤ l.length)
    {τ' : Tape} {pos' : ℤ} {p' : ℕ}
    (hout : ∀ q : ℤ, (q < n ∨ (l.length : ℤ) ≤ q) → τ' q = τ q)
    (hbl : BlankFrom τ' n (l.length - n)) (hpos : pos' = p') :
    TapeIs τ' pos' ⟨l.take n, p'⟩ := by
  have hh : Holds τ 0 l := h.holds
  have hbf : ∀ q : ℤ, q < 0 → τ q = none := h.before
  have hby : ∀ q : ℤ, (l.length : ℤ) ≤ q → τ q = none := h.beyond
  refine ⟨?_, ?_, ?_, hpos⟩
  · show Holds τ' 0 (l.take n)
    intro k hk
    rw [List.length_take] at hk
    rw [zero_add, hout k (Or.inl (by omega)), List.getElem_take]
    have := hh k (by omega)
    rwa [zero_add] at this
  · intro q hq
    rw [hout q (Or.inl (by omega))]
    exact hbf q hq
  · intro q hq
    show τ' q = none
    simp only [List.length_take, min_eq_left hn] at hq
    by_cases hq' : q < l.length
    · exact hbl q hq (by push_cast; omega)
    · rw [hout q (Or.inr (by omega))]
      exact hby q (by omega)

theorem of_unary {n : ℕ} (hu : Unary τ n) (hpos : pos = n) :
    TapeIs τ pos ⟨List.replicate n .one, n⟩ :=
  ⟨hu.1, fun q hq => hu.2.2 q hq, fun q hq => hu.2.1 q (by simpa using hq), hpos⟩

theorem unary {n : ℕ} (h : TapeIs τ pos ⟨List.replicate n .one, n⟩) : Unary τ n :=
  ⟨h.holds, fun q hq => h.beyond q (by simpa using hq), fun q hq => h.before q hq⟩

theorem envTape {env : Env} {p : ℕ} (h : TapeIs τ pos ⟨envRepr env, p⟩) : EnvTape τ env :=
  ⟨h.holds, fun q hq => h.before q hq, fun q hq => h.beyond q hq⟩

end TapeIs

/-! ## A configuration -/

/-- The configuration `c` has control `q` and its work tapes are as described by `ds`. -/
def Desc (c : Cfg input) (q : Option Ctl) (ds : WT → TapeSt) : Prop :=
  c.state = q ∧ ∀ t, TapeIs (c.workTapes t) (c.workTapePos t) (ds t)

namespace Desc

variable {c : Cfg input} {q : Option Ctl} {ds : WT → TapeSt}

theorem state (h : Desc c q ds) : c.state = q := h.1
theorem tape (h : Desc c q ds) (t : WT) : TapeIs (c.workTapes t) (c.workTapePos t) (ds t) := h.2 t
theorem pos (h : Desc c q ds) (t : WT) : c.workTapePos t = (ds t).p := (h.2 t).pos_eq
theorem read (h : Desc c q ds) (t : WT) : c.workTapes t (c.workTapePos t) = (ds t).l[(ds t).p]? :=
  (h.2 t).read_pos

theorem cast (h : Desc c q ds) {q' : Option Ctl} {ds' : WT → TapeSt} (hq : q = q')
    (hds : ds = ds') : Desc c q' ds' := hq ▸ hds ▸ h

/-- A run touching only the tapes in `SW`, whose new descriptions are given. -/
theorem of_untouched (h : Desc c q ds) {c' : Cfg input} {SW : List WT}
    (hu : Untouched c c' [] SW) {q' : Option Ctl} (hq' : c'.state = q') {ds' : WT → TapeSt}
    (hT : ∀ t ∈ SW, TapeIs (c'.workTapes t) (c'.workTapePos t) (ds' t))
    (hS : ∀ t, t ∉ SW → ds' t = ds t) : Desc c' q' ds' := by
  refine ⟨hq', fun t => ?_⟩
  by_cases ht : t ∈ SW
  · exact hT t ht
  · rw [hS t ht, (hu.tapes ht), (hu.pos ht)]
    exact h.tape t

end Desc

/-! ## The routines on descriptions -/

section Routines

variable {k : ProgId} {pc : Fin maxPc} {c : Cfg input} {ds : WT → TapeSt}

theorem D_write {t : WT} {s : Sym} (hins : instrAt k pc = .write t s) (hpc : pc.val + 1 < maxPc)
    (hd : Desc c (at_ k pc) ds) (hp : (ds t).p ≤ (ds t).l.length) :
    ∃ c', Reach c 1 c' [] ∧
      Desc c' (next_ k pc hpc) (Function.update ds t ⟨overwrite (ds t).l (ds t).p [s], (ds t).p + 1⟩) := by
  obtain ⟨c', hr, hs, hu, htape, hpos⟩ := exec_write hins hpc c hd.state
  refine ⟨c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [Function.update_self]
    refine (hd.tape t').of_overwrite hp ?_ ?_ ?_
    · rw [Holds.singleton_iff, htape, ← hd.pos, Function.update_self]
    · intro q hq
      rw [htape, hd.pos, Function.update_of_ne (by simp only [List.length_singleton] at hq; omega)]
    · rw [hpos, hd.pos]; push_cast; ring
  · intro t' ht'
    exact Function.update_of_ne (by simpa using ht') _ _

theorem D_move_right {t : WT} (hins : instrAt k pc = .move t true) (hpc : pc.val + 1 < maxPc)
    (hd : Desc c (at_ k pc) ds) :
    ∃ c', Reach c 1 c' [] ∧ Desc c' (next_ k pc hpc) (Function.update ds t ⟨(ds t).l, (ds t).p + 1⟩) := by
  obtain ⟨c', hr, hs, hu, htape, hpos⟩ := exec_move hins hpc c hd.state
  refine ⟨c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [Function.update_self]
    exact (hd.tape t').of_same htape (by rw [hpos, hd.pos]; simp)
  · intro t' ht'
    exact Function.update_of_ne (by simpa using ht') _ _

theorem D_move_left {t : WT} (hins : instrAt k pc = .move t false) (hpc : pc.val + 1 < maxPc)
    (hd : Desc c (at_ k pc) ds) (hp : 1 ≤ (ds t).p) :
    ∃ c', Reach c 1 c' [] ∧ Desc c' (next_ k pc hpc) (Function.update ds t ⟨(ds t).l, (ds t).p - 1⟩) := by
  obtain ⟨c', hr, hs, hu, htape, hpos⟩ := exec_move hins hpc c hd.state
  refine ⟨c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [Function.update_self]
    exact (hd.tape t').of_same htape (by rw [hpos, hd.pos]; simp; omega)
  · intro t' ht'
    exact Function.update_of_ne (by simpa using ht') _ _

theorem D_rewind {t : WT} (hins : instrAt k pc = .rewind t) (hpc : pc.val + 1 < maxPc)
    (hd : Desc c (at_ k pc) ds) (hp : (ds t).p ≤ (ds t).l.length) :
    ∃ c', Reach c ((ds t).p + 2) c' [] ∧ Desc c' (next_ k pc hpc) (Function.update ds t ⟨(ds t).l, 0⟩) := by
  have hT := hd.tape t
  obtain ⟨c', hr, hs, hu, htape, hpos⟩ := exec_rewind hins hpc (ds t).p c hd.state
    (by
      intro q h1 h2
      rw [hd.pos] at h1 h2
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = n := ⟨q.toNat, by omega⟩
      rw [hT.read, List.getElem?_eq_getElem (by omega)]
      simp)
    (by rw [hd.pos]; exact hT.before _ (by omega))
  refine ⟨c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [Function.update_self]
    exact hT.of_same htape (by rw [hpos, hd.pos]; simp)
  · intro t' ht'
    exact Function.update_of_ne (by simpa using ht') _ _

theorem D_toEnd {t : WT} (hins : instrAt k pc = .toEnd t) (hpc : pc.val + 1 < maxPc)
    (hd : Desc c (at_ k pc) ds) (hp : (ds t).p ≤ (ds t).l.length) :
    ∃ c', Reach c ((ds t).l.length - (ds t).p + 1) c' [] ∧
      Desc c' (next_ k pc hpc) (Function.update ds t ⟨(ds t).l, (ds t).l.length⟩) := by
  have hT := hd.tape t
  obtain ⟨c', hr, hs, hu, htape, hpos⟩ := exec_toEnd hins hpc ((ds t).l.drop (ds t).p) c hd.state
    (by rw [hd.pos]; exact hT.holds_drop _) (by rw [hd.pos]; exact hT.blank_after_drop _)
  refine ⟨c', hr.cast_n (by simp), hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [Function.update_self]
    exact hT.of_same htape (by rw [hpos, hd.pos]; simp; omega)
  · intro t' ht'
    exact Function.update_of_ne (by simpa using ht') _ _

theorem D_eraseRight {t : WT} (hins : instrAt k pc = .eraseRight t) (hpc : pc.val + 1 < maxPc)
    (hd : Desc c (at_ k pc) ds) (hp : (ds t).p ≤ (ds t).l.length)
    (hfr : ∀ s ∈ (ds t).l.drop (ds t).p, s ≠ .fr) :
    ∃ c', Reach c (2 * ((ds t).l.length - (ds t).p) + 1) c' [] ∧
      Desc c' (next_ k pc hpc) (Function.update ds t ⟨(ds t).l.take (ds t).p, (ds t).p⟩) := by
  have hT := hd.tape t
  obtain ⟨c', hr, hs, hu, hout, hbl, hpos⟩ := exec_eraseRight hins hpc ((ds t).l.drop (ds t).p) c
    hd.state (by rw [hd.pos]; exact hT.holds_drop _) (by rw [hd.pos]; exact hT.blank_after_drop _)
  refine ⟨c', hr.cast_n (by simp), hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [Function.update_self]
    refine hT.of_truncate (n := (ds t').p) hp ?_ ?_ (by rw [hpos, hd.pos])
    · intro q hq
      apply hout
      rw [hd.pos]
      simp only [List.length_drop]
      rcases hq with hq | hq
      · exact Or.inl hq
      · right; push_cast; omega
    · rw [hd.pos] at hbl
      simpa using hbl
  · intro t' ht'
    exact Function.update_of_ne (by simpa using ht') _ _

theorem D_copyUntil {m : Option Sym} {src dst : WT} (hins : instrAt k pc = .copyUntil m src dst)
    (hpc : pc.val + 1 < maxPc) (hsd : src ≠ dst) (hd : Desc c (at_ k pc) ds)
    {l₁ w l₂ : List Sym} (hsrc : (ds src).l = l₁ ++ w ++ l₂) (hsp : (ds src).p = l₁.length)
    (hm : ∀ s ∈ w, some s ≠ m) (hend : l₂[0]? = m) (hdp : (ds dst).p ≤ (ds dst).l.length) :
    ∃ c', Reach c (w.length + 1) c' [] ∧
      Desc c' (next_ k pc hpc)
        (Function.update (Function.update ds src ⟨(ds src).l, l₁.length + w.length⟩) dst
          ⟨overwrite (ds dst).l (ds dst).p w, (ds dst).p + w.length⟩) := by
  have hS := hd.tape src
  have hD := hd.tape dst
  obtain ⟨c', hr, hs, hu, hstape, hspos, hdh, hdout, hdpos⟩ := exec_copyUntil hins hpc hsd w c
    hd.state (by rw [hd.pos, hsp]; exact hS.holds_sub hsrc) hm
    (by
      have := hS.read (l₁.length + w.length)
      rw [hsrc, List.getElem?_append_right (by simp), List.length_append, Nat.sub_self] at this
      rw [hd.pos, hsp, ← Nat.cast_add, this, hend])
  refine ⟨c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl
    · rw [Function.update_of_ne hsd, Function.update_self]
      exact hS.of_same hstape (by rw [hspos, hd.pos, hsp]; push_cast; ring)
    · rw [Function.update_self]
      refine hD.of_overwrite hdp ?_ ?_ ?_
      · rw [← hd.pos]; exact hdh
      · intro q hq; exact hdout q (by rw [hd.pos]; exact hq)
      · rw [hdpos, hd.pos]; push_cast; ring
  · intro t' ht'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at ht'
    rw [Function.update_of_ne ht'.2, Function.update_of_ne ht'.1]

theorem D_branch_taken {t : WT} {s : Option Sym} {target : ProgId}
    (hins : instrAt k pc = .branch t s target) (hd : Desc c (at_ k pc) ds)
    (hs : (ds t).l[(ds t).p]? = s) :
    ∃ c', Reach c 1 c' [] ∧ Desc c' (at_ target ⟨0, by decide⟩) ds := by
  obtain ⟨c', hr, hst, hu, hall⟩ := exec_branch_taken hins c hd.state (by rw [hd.read]; exact hs)
  exact ⟨c', hr, hd.of_untouched (SW := []) (hu.mono (by simp) (by simp)) hst (by simp)
    (fun _ _ => rfl)⟩

theorem D_branch_not {t : WT} {s : Option Sym} {target : ProgId}
    (hins : instrAt k pc = .branch t s target) (hpc : pc.val + 1 < maxPc)
    (hd : Desc c (at_ k pc) ds) (hs : (ds t).l[(ds t).p]? ≠ s) :
    ∃ c', Reach c 1 c' [] ∧ Desc c' (next_ k pc hpc) ds := by
  obtain ⟨c', hr, hst, hu, hall⟩ := exec_branch_not hins hpc c hd.state (by rw [hd.read]; exact hs)
  exact ⟨c', hr, hd.of_untouched (SW := []) (hu.mono (by simp) (by simp)) hst (by simp)
    (fun _ _ => rfl)⟩

theorem D_jump {target : ProgId} (hins : instrAt k pc = .jump target) (hd : Desc c (at_ k pc) ds) :
    ∃ c', Reach c 1 c' [] ∧ Desc c' (at_ target ⟨0, by decide⟩) ds := by
  obtain ⟨c', hr, hst, hu, hall⟩ := exec_jump hins c hd.state
  exact ⟨c', hr, hd.of_untouched (SW := []) (hu.mono (by simp) (by simp)) hst (by simp)
    (fun _ _ => rfl)⟩

theorem D_leftToMarker {m : Sym} {t : WT} (hins : instrAt k pc = .leftToMarker m t)
    (hpc : pc.val + 1 < maxPc) (hd : Desc c (at_ k pc) ds) {l₁ w l₂ : List Sym}
    (hl : (ds t).l = l₁ ++ w ++ l₂) (hp : (ds t).p = l₁.length + w.length)
    (hm : ∀ s ∈ w, s ≠ m) (hl₁ : l₁ = [] ∨ ∃ l₀, l₁ = l₀ ++ [m]) :
    ∃ c', Reach c (w.length + 2) c' [] ∧ Desc c' (next_ k pc hpc) (Function.update ds t ⟨(ds t).l, l₁.length⟩) := by
  have hT := hd.tape t
  obtain ⟨c', hr, hs, hu, htape, hpos⟩ := exec_leftToMarker hins hpc w c hd.state
    (by
      rw [hd.pos, hp]
      have := hT.holds_sub hl
      convert this using 2; push_cast; ring)
    hm
    (by
      rw [hd.pos, hp]
      rcases hl₁ with rfl | ⟨l₀, rfl⟩
      · right; exact hT.before _ (by simp)
      · left
        have := hT.read l₀.length
        rw [hl, List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at this
        convert this using 2
        simp only [List.length_append, List.length_singleton]; push_cast; ring)
  refine ⟨c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [Function.update_self]
    exact hT.of_same htape (by rw [hpos, hd.pos, hp]; push_cast; ring)
  · intro t' ht'
    exact Function.update_of_ne (by simpa using ht') _ _

theorem D_popBack {m : Sym} {t : WT} (hins : instrAt k pc = .popBack m t)
    (hpc : pc.val + 1 < maxPc) (hd : Desc c (at_ k pc) ds) {l₁ w : List Sym} {a : Sym}
    (hl : (ds t).l = l₁ ++ w ++ [a]) (hp : (ds t).p = (ds t).l.length)
    (hm : ∀ s ∈ w, s ≠ m) (hl₁ : l₁ = [] ∨ ∃ l₀, l₁ = l₀ ++ [m]) :
    ∃ c', Reach c (w.length + 3) c' [] ∧ Desc c' (next_ k pc hpc) (Function.update ds t ⟨l₁, l₁.length⟩) := by
  have hT := hd.tape t
  have hlen : (ds t).l.length = l₁.length + w.length + 1 := by rw [hl]; simp; omega
  obtain ⟨c', hr, hs, hu, hout, hbl, hpos⟩ := exec_popBack hins hpc w a c hd.state
    (by
      rw [hd.pos, hp, hlen]
      have := hT.holds_sub (l₁ := l₁) (l₂ := w ++ [a]) (l₃ := [])
        (by rw [hl, List.append_nil, List.append_assoc])
      convert this using 2; push_cast; ring)
    hm
    (by
      rw [hd.pos, hp, hlen]
      rcases hl₁ with rfl | ⟨l₀, rfl⟩
      · right; exact hT.before _ (by simp)
      · left
        have := hT.read l₀.length
        rw [hl, List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at this
        convert this using 2
        simp only [List.length_append, List.length_singleton]; push_cast; ring)
  refine ⟨c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [Function.update_self]
    have hpre : (ds t').l.take l₁.length = l₁ := by rw [hl, List.append_assoc, List.take_left]
    have := hT.of_truncate (n := l₁.length) (p' := l₁.length) (pos' := c'.workTapePos t')
      (by omega) (τ' := c'.workTapes t')
      (by
        intro q hq
        apply hout
        rw [hd.pos, hp, hlen]
        rcases hq with hq | hq
        · left; push_cast; omega
        · right; push_cast at hq ⊢; omega)
      (by
        intro q h1 h2
        apply hbl
        · rw [hd.pos, hp, hlen]; push_cast; omega
        · rw [hd.pos, hp, hlen]; push_cast at h2 ⊢; omega)
      (by rw [hpos, hd.pos, hp, hlen]; push_cast; ring)
    rwa [hpre] at this
  · intro t' ht'
    exact Function.update_of_ne (by simpa using ht') _ _

theorem D_popBack_empty {m : Sym} {t : WT} (hins : instrAt k pc = .popBack m t)
    (hpc : pc.val + 1 < maxPc) (hd : Desc c (at_ k pc) ds) (hl : (ds t).l = [])
    (hp : (ds t).p = 0) :
    ∃ c', Reach c 2 c' [] ∧ Desc c' (next_ k pc hpc) ds := by
  have hT := hd.tape t
  obtain ⟨c', hr, hs, hu, htape, hpos⟩ := exec_popBack_empty hins hpc c hd.state
    (by rw [hd.pos, hp]; exact hT.before _ (by norm_num))
  refine ⟨c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    have e : ds t' = ⟨[], 0⟩ := TapeSt.ext hl hp
    have := hT
    rw [e] at this ⊢
    exact this.of_same htape (by rw [hpos, hd.pos, hp])
  · intro _ _; rfl

theorem D_charge (hins : instrAt k pc = .charge false) (hpc : pc.val + 1 < maxPc)
    (hd : Desc c (at_ k pc) ds) {r : ℕ} (hb : ds BUD = ⟨List.replicate (r + 1) .one, r + 1⟩) :
    ∃ c', Reach c 2 c' [] ∧ Desc c' (next_ k pc hpc) (Function.update ds BUD ⟨List.replicate r .one, r⟩) := by
  have hT := hd.tape BUD
  rw [hb] at hT
  obtain ⟨c', hr, hs, hu, hun, hpos⟩ := exec_charge_one hins hpc c hd.state hT.unary
    (by rw [hd.pos, hb]; simp)
  refine ⟨c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_singleton] at ht'
    subst ht'
    rw [Function.update_self]
    exact TapeIs.of_unary hun hpos
  · intro t' ht'
    exact Function.update_of_ne (by simpa using ht') _ _

theorem D_charge_fail (hins : instrAt k pc = .charge false) (hd : Desc c (at_ k pc) ds)
    (hb : ds BUD = ⟨[], 0⟩) : HaltsIn c 2 := by
  have hT := hd.tape BUD
  rw [hb] at hT
  exact exec_charge_one_fail hins c hd.state (by simpa using (TapeIs.unary (n := 0) hT))

theorem D_getEnv (hins : instrAt k pc = .getEnv) (hpc : pc.val + 1 < maxPc)
    (hd : Desc c (at_ k pc) ds) {env : Env} (hE : ds E = ⟨envRepr env, (envRepr env).length⟩)
    {i : ℕ} {l₁ l₂ : List Sym} (hC : (ds C).l = l₁ ++ S (Data.ofNat i) ++ l₂)
    (hCp : (ds C).p = l₁.length) (hX : (ds X).p ≤ (ds X).l.length) :
    ∃ n ≤ 3 * i + 3 * (envRepr env).length + 9, ∃ c', Reach c n c' [] ∧
      Desc c' (next_ k pc hpc)
        (Function.update (Function.update ds C ⟨(ds C).l, l₁.length + (2 * i + 1)⟩) X
          ⟨overwrite (ds X).l (ds X).p (S (Env.get env i)), (ds X).p + (S (Env.get env i)).length⟩) := by
  have hTE := hd.tape E
  rw [hE] at hTE
  have hTC := hd.tape C
  have hTX := hd.tape X
  obtain ⟨n, hn, c', hr, hs, hu, hCt, hCp', hEt, hEp', hde⟩ := exec_getEnv hins hpc env i c hd.state
    hTE.envTape (by rw [hd.pos, hE]) (by rw [hd.pos, hCp]; exact hTC.holds_sub hC)
  refine ⟨n, hn, c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · rw [Function.update_of_ne (by decide), Function.update_self]
      exact hTC.of_same hCt (by rw [hCp', hd.pos, hCp]; push_cast; ring)
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hE]
      exact hTE.of_same hEt (by rw [hEp'])
    · rw [Function.update_self]
      refine hTX.of_overwrite hX ?_ ?_ ?_
      · rw [← hd.pos]; exact hde.holds
      · intro q hq; exact hde.outside q (by rw [hd.pos]; exact hq)
      · rw [hde.pos, hd.pos]; push_cast; ring
  · intro t' ht'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at ht'
    rw [Function.update_of_ne ht'.2.2, Function.update_of_ne ht'.1]

theorem D_copyTree {src t : WT} (hins : instrAt k pc = .copyTree src (some t) false)
    (hpc : pc.val + 1 < maxPc) (hst : src ≠ t) (hsc : src ≠ CNT) (htc : t ≠ CNT)
    (hd : Desc c (at_ k pc) ds) (hcnt : ds CNT = ⟨[], 0⟩) {v : Data} {l₁ l₂ : List Sym}
    (hsrc : (ds src).l = l₁ ++ S v ++ l₂) (hsp : (ds src).p = l₁.length)
    (htp : (ds t).p ≤ (ds t).l.length) :
    ∃ n ≤ 3 * v.size + 1, ∃ c', Reach c n c' [] ∧
      Desc c' (next_ k pc hpc)
        (Function.update (Function.update ds src ⟨(ds src).l, l₁.length + v.size⟩) t
          ⟨overwrite (ds t).l (ds t).p (S v), (ds t).p + v.size⟩) := by
  have hS := hd.tape src
  have hT := hd.tape t
  have hN := hd.tape CNT
  rw [hcnt] at hN
  obtain ⟨n, hn, c', hr, hs, hu, hst', hsp', hcnt', hcp', hde⟩ := exec_copyTree hins hpc hst hsc htc v
    c hd.state (by simpa using (TapeIs.unary (n := 0) hN)) (by rw [hd.pos, hcnt]; simp)
    (by rw [hd.pos, hsp]; exact hS.holds_sub hsrc)
  refine ⟨n, hn, c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl
    · rw [Function.update_of_ne hst, Function.update_self]
      exact hS.of_same hst' (by rw [hsp', hd.pos, hsp]; push_cast; ring)
    · rw [Function.update_of_ne htc.symm, Function.update_of_ne hsc.symm, hcnt]
      have := TapeIs.of_unary hcnt' hcp'
      simpa using this
    · rw [Function.update_self]
      refine hT.of_overwrite htp ?_ ?_ ?_
      · rw [← hd.pos]; exact hde.holds
      · intro q hq; exact hde.outside q (by rw [hd.pos]; exact hq)
      · rw [hde.pos, hd.pos, length_S]; push_cast; ring
  · intro t' ht'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at ht'
    rw [Function.update_of_ne ht'.2.2, Function.update_of_ne ht'.1]

theorem D_skipTree {src : WT} (hins : instrAt k pc = .copyTree src none false)
    (hpc : pc.val + 1 < maxPc) (hsc : src ≠ CNT) (hd : Desc c (at_ k pc) ds)
    (hcnt : ds CNT = ⟨[], 0⟩) {v : Data} {l₁ l₂ : List Sym}
    (hsrc : (ds src).l = l₁ ++ S v ++ l₂) (hsp : (ds src).p = l₁.length) :
    ∃ n ≤ 3 * v.size + 1, ∃ c', Reach c n c' [] ∧
      Desc c' (next_ k pc hpc) (Function.update ds src ⟨(ds src).l, l₁.length + v.size⟩) := by
  have hS := hd.tape src
  have hN := hd.tape CNT
  rw [hcnt] at hN
  obtain ⟨n, hn, c', hr, hs, hu, hst', hsp', hcnt', hcp'⟩ := exec_skipTree hins hpc hsc v
    c hd.state (by simpa using (TapeIs.unary (n := 0) hN)) (by rw [hd.pos, hcnt]; simp)
    (by rw [hd.pos, hsp]; exact hS.holds_sub hsrc)
  refine ⟨n, hn, c', hr, hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl
    · rw [Function.update_self]
      exact hS.of_same hst' (by rw [hsp', hd.pos, hsp]; push_cast; ring)
    · rw [Function.update_of_ne hsc.symm, hcnt]
      have := TapeIs.of_unary hcnt' hcp'
      simpa using this
  · intro t' ht'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at ht'
    rw [Function.update_of_ne ht'.1]

theorem D_copyTree_charge {src t : WT} (hins : instrAt k pc = .copyTree src (some t) true)
    (hpc : pc.val + 1 < maxPc) (hst : src ≠ t) (hsc : src ≠ CNT) (htc : t ≠ CNT) (hsb : src ≠ BUD)
    (htb : t ≠ BUD) (hd : Desc c (at_ k pc) ds) (hcnt : ds CNT = ⟨[], 0⟩) {r : ℕ}
    (hbud : ds BUD = ⟨List.replicate r .one, r⟩) {v : Data} {l₁ l₂ : List Sym}
    (hsrc : (ds src).l = l₁ ++ S v ++ l₂) (hsp : (ds src).p = l₁.length)
    (htp : (ds t).p ≤ (ds t).l.length) (hr : v.size ≤ r) :
    ∃ n ≤ 4 * v.size + 1, ∃ c', Reach c n c' [] ∧
      Desc c' (next_ k pc hpc)
        (Function.update (Function.update (Function.update ds src ⟨(ds src).l, l₁.length + v.size⟩) t
          ⟨overwrite (ds t).l (ds t).p (S v), (ds t).p + v.size⟩) BUD
          ⟨List.replicate (r - v.size) .one, r - v.size⟩) := by
  have hS := hd.tape src
  have hT := hd.tape t
  have hN := hd.tape CNT
  rw [hcnt] at hN
  have hB := hd.tape BUD
  rw [hbud] at hB
  obtain ⟨n, hn, c', hr', hs, hu, hst', hsp', hcnt', hcp', hbud', hbp', hde⟩ :=
    exec_copyTree_charge hins hpc hst hsc htc hsb htb v c hd.state
      (by simpa using (TapeIs.unary (n := 0) hN)) (by rw [hd.pos, hcnt]; simp) hB.unary
      (by rw [hd.pos, hbud]) hr (by rw [hd.pos, hsp]; exact hS.holds_sub hsrc)
  refine ⟨n, hn, c', hr', hd.of_untouched hu hs ?_ ?_⟩
  · intro t' ht'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · rw [Function.update_of_ne hsb, Function.update_of_ne hst, Function.update_self]
      exact hS.of_same hst' (by rw [hsp', hd.pos, hsp]; push_cast; ring)
    · have hcb : CNT ≠ BUD := by decide
      rw [Function.update_of_ne hcb, Function.update_of_ne htc.symm, Function.update_of_ne hsc.symm,
        hcnt]
      have := TapeIs.of_unary hcnt' hcp'
      simpa using this
    · rw [Function.update_of_ne htb, Function.update_self]
      refine hT.of_overwrite htp ?_ ?_ ?_
      · rw [← hd.pos]; exact hde.holds
      · intro q hq; exact hde.outside q (by rw [hd.pos]; exact hq)
      · rw [hde.pos, hd.pos, length_S]; push_cast; ring
    · rw [Function.update_self]
      exact TapeIs.of_unary hbud' hbp'
  · intro t' ht'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at ht'
    rw [Function.update_of_ne ht'.2.2.2, Function.update_of_ne ht'.2.2.1, Function.update_of_ne ht'.1]

theorem D_copyTree_charge_fail {src t : WT} (hins : instrAt k pc = .copyTree src (some t) true)
    (hpc : pc.val + 1 < maxPc) (hst : src ≠ t) (hsc : src ≠ CNT) (htc : t ≠ CNT) (hsb : src ≠ BUD)
    (htb : t ≠ BUD) (hd : Desc c (at_ k pc) ds) (hcnt : ds CNT = ⟨[], 0⟩) {r : ℕ}
    (hbud : ds BUD = ⟨List.replicate r .one, r⟩) {v : Data} {l₁ l₂ : List Sym}
    (hsrc : (ds src).l = l₁ ++ S v ++ l₂) (hsp : (ds src).p = l₁.length) (hr : r < v.size) :
    HaltsIn c (4 * v.size + 1) := by
  have hS := hd.tape src
  have hN := hd.tape CNT
  rw [hcnt] at hN
  have hB := hd.tape BUD
  rw [hbud] at hB
  exact exec_copyTree_charge_fail hins hpc hst hsc htc hsb htb v c hd.state
    (by simpa using (TapeIs.unary (n := 0) hN)) (by rw [hd.pos, hcnt]; simp) hB.unary
    (by rw [hd.pos, hbud]) hr (by rw [hd.pos, hsp]; exact hS.holds_sub hsrc)

end Routines

end MIPRE.TM.Interp

end


