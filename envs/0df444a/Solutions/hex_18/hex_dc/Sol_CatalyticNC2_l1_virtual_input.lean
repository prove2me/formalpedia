-- Prove2me | solution 1 for CatalyticNC2.l1_virtual_input
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T12:12:16.988797+00:00
-- url     : https://prove2.me/submissions/51dfede8-e8bb-43c1-855e-46d0d63fef83

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual

namespace VirtIn
open CatalyticMatching.Impl CatalyticNC2

variable {R E : ℕ}

/-- Preparation program run before testing a translated condition. -/
def prep (Rd : Prog (R + (E + 2))) : Cond R → Prog (R + (E + 2))
  | .zero _ => .skip
  | .lt _ _ => .skip
  | .odd _ => .skip
  | .inSym none => Rd
  | .inSym (some false) => Rd
  | .inSym (some true) => .seq Rd (.op (.dec (Fin.natAdd R (1 : Fin (E + 2)))))
  | .catSym _ => .skip
  | .inOrigin => .skip
  | .catOrigin => .skip
  | .neg c => prep Rd c

/-- The translated condition, tested after `prep`. -/
def tcond (E : ℕ) : Cond R → Cond (R + (E + 2))
  | .zero r => .zero (Fin.castAdd (E + 2) r)
  | .lt r s => .lt (Fin.castAdd (E + 2) r) (Fin.castAdd (E + 2) s)
  | .odd r => .odd (Fin.castAdd (E + 2) r)
  | .inSym none => .zero (Fin.natAdd R (1 : Fin (E + 2)))
  | .inSym (some false) => .odd (Fin.natAdd R (1 : Fin (E + 2)))
  | .inSym (some true) => .neg (.zero (Fin.natAdd R (1 : Fin (E + 2))))
  | .catSym v => .catSym v
  | .inOrigin => .zero (Fin.natAdd R (0 : Fin (E + 2)))
  | .catOrigin => .catOrigin
  | .neg c => .neg (tcond E c)

/-- Translation of a single operation. -/
def tOp (Rd : Prog (R + (E + 2))) : Op R → Prog (R + (E + 2))
  | .inc r => .op (.inc (Fin.castAdd (E + 2) r))
  | .dec r => .op (.dec (Fin.castAdd (E + 2) r))
  | .clr r => .op (.clr (Fin.castAdd (E + 2) r))
  | .mov r s => .op (.mov (Fin.castAdd (E + 2) r) (Fin.castAdd (E + 2) s))
  | .add r s => .op (.add (Fin.castAdd (E + 2) r) (Fin.castAdd (E + 2) s))
  | .sub r s => .op (.sub (Fin.castAdd (E + 2) r) (Fin.castAdd (E + 2) s))
  | .shl r => .op (.shl (Fin.castAdd (E + 2) r))
  | .shr r => .op (.shr (Fin.castAdd (E + 2) r))
  | .inL => .op (.dec (Fin.natAdd R (0 : Fin (E + 2))))
  | .inR => .seq Rd (.ite (.zero (Fin.natAdd R (1 : Fin (E + 2))))
      (.ite (.zero (Fin.natAdd R (0 : Fin (E + 2))))
        (.op (.inc (Fin.natAdd R (0 : Fin (E + 2))))) .skip)
      (.op (.inc (Fin.natAdd R (0 : Fin (E + 2))))))
  | .catL => .op .catL
  | .catR => .op .catR
  | .catW b => .op (.catW b)
  | .emit b => .op (.emit b)

/-- Translation of a program on the virtual input to a program on the real input. -/
def tr (Rd : Prog (R + (E + 2))) : Prog R → Prog (R + (E + 2))
  | .skip => .skip
  | .op o => tOp Rd o
  | .seq p q => .seq (tr Rd p) (tr Rd q)
  | .ite c p q => .seq (prep Rd c) (.ite (tcond E c) (tr Rd p) (tr Rd q))
  | .loop c p => .seq (prep Rd c) (.loop (tcond E c) (.seq (tr Rd p) (prep Rd c)))

theorem cast_ne_nat (r : Fin R) (j : Fin (E + 2)) :
    Fin.castAdd (E + 2) r ≠ Fin.natAdd R j := by
  intro e
  have h3 : r.val = R + j.val := congrArg Fin.val e
  have := r.isLt
  omega

theorem nat0_ne_nat1 :
    Fin.natAdd R (0 : Fin (E + 2)) ≠ Fin.natAdd R (1 : Fin (E + 2)) := by
  intro e
  have h3 : R + ((0 : Fin (E + 2)) : ℕ) = R + ((1 : Fin (E + 2)) : ℕ) := congrArg Fin.val e
  simp at h3

theorem code_none (o : Option Bool) : (symCode o == 0) = (o == none) := by
  rcases o with _ | _ | _ <;> rfl

theorem code_false (o : Option Bool) : (symCode o % 2 == 1) = (o == some false) := by
  rcases o with _ | _ | _ <;> rfl

theorem code_true (o : Option Bool) : (!(symCode o - 1 == 0)) = (o == some true) := by
  rcases o with _ | _ | _ <;> rfl

theorem symCode_eq_zero (o : Option Bool) : symCode o = 0 ↔ o = none := by
  rcases o with _ | _ | _ <;> simp [symCode]

theorem symAt_eq_none (y : List Bool) (p : ℕ) :
    symAt y p = none ↔ (p = 0 ∨ y.length < p) := by
  unfold symAt
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, if_false, false_or, List.getElem?_eq_none_iff]
    omega

section
variable {w : List Bool} {W : ℕ} {s : St R} {ŝ : St (R + (E + 2))}

theorem vrel_setReg (h : VRel w W s ŝ) (r : Fin R) (v v' : ℕ) (hv : v' = v) :
    VRel w W (setReg s r v) (setReg ŝ (Fin.castAdd (E + 2) r) v') := by
  subst hv
  refine ⟨fun r' => ?_, ?_, h.cat, h.ch, h.out, fun j => ?_, h.ih⟩
  · show Function.update ŝ.reg (Fin.castAdd (E + 2) r) _ (Fin.castAdd (E + 2) r')
      = Function.update s.reg r _ r'
    by_cases hr : r' = r
    · subst hr; simp
    · have hne : Fin.castAdd (E + 2) r' ≠ Fin.castAdd (E + 2) r := by
        intro e
        have h3 : (Fin.castAdd (E + 2) r').val = (Fin.castAdd (E + 2) r).val :=
          congrArg Fin.val e
        exact hr (Fin.ext h3)
      rw [Function.update_of_ne hne, Function.update_of_ne hr]; exact h.reg r'
  · show Function.update ŝ.reg (Fin.castAdd (E + 2) r) _ (Fin.natAdd R 0) = s.ih
    rw [Function.update_of_ne (cast_ne_nat r 0).symm]; exact h.pos
  · show Function.update ŝ.reg (Fin.castAdd (E + 2) r) _ (Fin.natAdd R j) < 2 ^ W
    rw [Function.update_of_ne (cast_ne_nat r j).symm]; exact h.scr j

theorem vrel_setSym (h : VRel w W s ŝ) (v : ℕ) (hv : v < 2 ^ W) :
    VRel w W s (setReg ŝ (Fin.natAdd R (1 : Fin (E + 2))) v) := by
  refine ⟨fun r => ?_, ?_, h.cat, h.ch, h.out, fun j => ?_, h.ih⟩
  · show Function.update ŝ.reg (Fin.natAdd R 1) v (Fin.castAdd (E + 2) r) = s.reg r
    rw [Function.update_of_ne (cast_ne_nat r 1)]; exact h.reg r
  · show Function.update ŝ.reg (Fin.natAdd R 1) v (Fin.natAdd R 0) = s.ih
    rw [Function.update_of_ne nat0_ne_nat1]; exact h.pos
  · show Function.update ŝ.reg (Fin.natAdd R 1) v (Fin.natAdd R j) < 2 ^ W
    rw [Function.update_apply]; split_ifs
    · exact hv
    · exact h.scr j

theorem vrel_setPos (h : VRel w W s ŝ) (v v' : ℕ) (hv' : v' = v) (hv : v < 2 ^ W) :
    VRel w W { s with ih := v } (setReg ŝ (Fin.natAdd R (0 : Fin (E + 2))) v') := by
  subst hv'
  refine ⟨fun r => ?_, ?_, h.cat, h.ch, h.out, fun j => ?_, h.ih⟩
  · show Function.update ŝ.reg (Fin.natAdd R 0) _ (Fin.castAdd (E + 2) r) = s.reg r
    rw [Function.update_of_ne (cast_ne_nat r 0)]; exact h.reg r
  · show Function.update ŝ.reg (Fin.natAdd R 0) _ (Fin.natAdd R 0) = _
    rw [Function.update_self]
  · show Function.update ŝ.reg (Fin.natAdd R 0) _ (Fin.natAdd R j) < 2 ^ W
    rw [Function.update_apply]; split_ifs
    · exact hv
    · exact h.scr j

end

section
variable {Rd : Prog (R + (E + 2))} {w y : List Bool} {W B : ℕ}

theorem reader (hR : ReaderOK R E Rd w y W B) {s : St R} {ŝ : St (R + (E + 2))}
    (h : VRel w W s ŝ) (hih : s.ih ≤ y.length + 1) :
    ∃ ŝ₁ t₁, Exec w W Rd ŝ ŝ₁ t₁ ∧ VRel w W s ŝ₁ ∧
      ŝ₁.reg (Fin.natAdd R (1 : Fin (E + 2))) = symCode (symAt y s.ih) ∧ t₁ ≤ B := by
  obtain ⟨ŝ₁, t₁, he, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ht⟩ :=
    hR ŝ h.scr (by rw [h.pos]; exact hih) h.ih
  refine ⟨ŝ₁, t₁, he, ⟨fun r => (h1 r).trans (h.reg r), h2.trans h.pos, h5.trans h.cat,
    h6.trans h.ch, h7.trans h.out, h4, h8⟩, ?_, ht⟩
  rw [h3, h.pos]

theorem cond_sim (hR : ReaderOK R E Rd w y W B) (c : Cond R) {s : St R}
    {ŝ : St (R + (E + 2))} (h : VRel w W s ŝ) (hih : s.ih ≤ y.length + 1) :
    ∃ ŝ₁ t₁, Exec w W (prep Rd c) ŝ ŝ₁ t₁ ∧ VRel w W s ŝ₁ ∧ t₁ ≤ B + 1 ∧
      (tcond E c).eval w ŝ₁ = c.eval y s := by
  induction c with
  | zero r =>
    exact ⟨ŝ, 0, .skip _, h, by omega, by simp [tcond, Cond.eval, h.reg]⟩
  | lt r₁ r₂ =>
    exact ⟨ŝ, 0, .skip _, h, by omega, by simp [tcond, Cond.eval, h.reg]⟩
  | odd r =>
    exact ⟨ŝ, 0, .skip _, h, by omega, by simp [tcond, Cond.eval, h.reg]⟩
  | inSym v =>
    obtain ⟨ŝ₁, t₁, he, hv, hsym, ht⟩ := reader hR h hih
    rcases v with _ | _ | _
    · refine ⟨ŝ₁, t₁, he, hv, by omega, ?_⟩
      show (ŝ₁.reg (Fin.natAdd R (1 : Fin (E + 2))) == 0) = (symAt y s.ih == none)
      rw [hsym]; exact code_none _
    · refine ⟨ŝ₁, t₁, he, hv, by omega, ?_⟩
      show (ŝ₁.reg (Fin.natAdd R (1 : Fin (E + 2))) % 2 == 1) = (symAt y s.ih == some false)
      rw [hsym]; exact code_false _
    · have hlt := hv.scr 1
      refine ⟨_, _, .seq he (.op _ _), vrel_setSym hv _ (by omega), by omega, ?_⟩
      show (!(Function.update ŝ₁.reg (Fin.natAdd R (1 : Fin (E + 2)))
        (ŝ₁.reg (Fin.natAdd R (1 : Fin (E + 2))) - 1) (Fin.natAdd R (1 : Fin (E + 2))) == 0))
        = (symAt y s.ih == some true)
      rw [Function.update_self, hsym]; exact code_true _
  | catSym v =>
    exact ⟨ŝ, 0, .skip _, h, by omega, by simp [tcond, Cond.eval, h.cat, h.ch]⟩
  | inOrigin =>
    exact ⟨ŝ, 0, .skip _, h, by omega, by simp [tcond, Cond.eval, h.pos]⟩
  | catOrigin =>
    exact ⟨ŝ, 0, .skip _, h, by omega, by simp [tcond, Cond.eval, h.ch]⟩
  | neg c ih =>
    obtain ⟨ŝ₁, t₁, he, hv, ht, hev⟩ := ih
    refine ⟨ŝ₁, t₁, he, hv, ht, ?_⟩
    show (!(tcond E c).eval w ŝ₁) = !(c.eval y s)
    rw [hev]

theorem op_sim (hW : y.length + 2 ≤ 2 ^ W) (hR : ReaderOK R E Rd w y W B) (o : Op R)
    {s : St R} {ŝ : St (R + (E + 2))} (h : VRel w W s ŝ) (hih : s.ih ≤ y.length + 1) :
    ∃ ŝ' t', Exec w W (tOp Rd o) ŝ ŝ' t' ∧ VRel w W (o.sem y W s) ŝ' ∧
      (o.sem y W s).ih ≤ y.length + 1 ∧ t' ≤ B + 3 := by
  cases o with
  | inc r =>
    exact ⟨_, 1, .op _ _, vrel_setReg h r _ _ (by simp [h.reg]), hih, by omega⟩
  | dec r =>
    exact ⟨_, 1, .op _ _, vrel_setReg h r _ _ (by simp [h.reg]), hih, by omega⟩
  | clr r =>
    exact ⟨_, 1, .op _ _, vrel_setReg h r _ _ rfl, hih, by omega⟩
  | mov r r' =>
    exact ⟨_, 1, .op _ _, vrel_setReg h r _ _ (by simp [h.reg]), hih, by omega⟩
  | add r r' =>
    exact ⟨_, 1, .op _ _, vrel_setReg h r _ _ (by simp [h.reg]), hih, by omega⟩
  | sub r r' =>
    exact ⟨_, 1, .op _ _, vrel_setReg h r _ _ (by simp [h.reg]), hih, by omega⟩
  | shl r =>
    exact ⟨_, 1, .op _ _, vrel_setReg h r _ _ (by simp [h.reg]), hih, by omega⟩
  | shr r =>
    exact ⟨_, 1, .op _ _, vrel_setReg h r _ _ (by simp [h.reg]), hih, by omega⟩
  | inL =>
    refine ⟨_, 1, .op _ _, vrel_setPos h _ _ (by rw [h.pos]) (by omega), ?_, by omega⟩
    show s.ih - 1 ≤ y.length + 1
    omega
  | inR =>
    obtain ⟨ŝ₁, t₁, he, hv, hsym, ht⟩ := reader hR h hih
    have hz : ŝ₁.reg (Fin.natAdd R (1 : Fin (E + 2))) = 0 ↔ (s.ih = 0 ∨ y.length < s.ih) := by
      rw [hsym, symCode_eq_zero, symAt_eq_none]
    have hpos := hv.pos
    have hbound : (Op.sem y W (Op.inR : Op R) s).ih ≤ y.length + 1 := by
      show (if s.ih ≤ y.length then s.ih + 1 else s.ih) ≤ y.length + 1
      split_ifs <;> omega
    by_cases h0 : s.ih = 0
    · have c1 : Cond.eval w (.zero (Fin.natAdd R (1 : Fin (E + 2)))) ŝ₁ = true := by
        have := hz.mpr (Or.inl h0)
        simp [Cond.eval, this]
      have c2 : Cond.eval w (.zero (Fin.natAdd R (0 : Fin (E + 2)))) ŝ₁ = true := by
        simp [Cond.eval, hpos, h0]
      refine ⟨_, _, .seq he (.iteT c1 (.iteT c2 (.op _ _))), ?_, hbound, by omega⟩
      refine vrel_setPos hv _ _ ?_ ?_
      · rw [hpos, if_pos (by omega), Nat.mod_eq_of_lt (by omega)]
      · split_ifs <;> omega
    · by_cases hle : s.ih ≤ y.length
      · have c1 : Cond.eval w (.zero (Fin.natAdd R (1 : Fin (E + 2)))) ŝ₁ = false := by
          have : ŝ₁.reg (Fin.natAdd R (1 : Fin (E + 2))) ≠ 0 := fun e => by
            have := hz.mp e; omega
          simp [Cond.eval, this]
        refine ⟨_, _, .seq he (.iteF c1 (.op _ _)), ?_, hbound, by omega⟩
        refine vrel_setPos hv _ _ ?_ ?_
        · rw [hpos, if_pos hle, Nat.mod_eq_of_lt (by omega)]
        · rw [if_pos hle]; omega
      · have c1 : Cond.eval w (.zero (Fin.natAdd R (1 : Fin (E + 2)))) ŝ₁ = true := by
          have := hz.mpr (Or.inr (by omega))
          simp [Cond.eval, this]
        have c2 : Cond.eval w (.zero (Fin.natAdd R (0 : Fin (E + 2)))) ŝ₁ = false := by
          simp [Cond.eval, hpos, h0]
        refine ⟨_, _, .seq he (.iteT c1 (.iteF c2 (.skip _))), ?_, hbound, by omega⟩
        have e : Op.sem y W (Op.inR : Op R) s = s := by
          show ({ s with ih := if s.ih ≤ y.length then s.ih + 1 else s.ih } : St R) = s
          rw [if_neg hle]
        rw [e]; exact hv
  | catL =>
    refine ⟨_, 1, .op _ _, ⟨h.reg, h.pos, h.cat, ?_, h.out, h.scr, h.ih⟩, hih, by omega⟩
    show ŝ.ch - 1 = s.ch - 1
    rw [h.ch]
  | catR =>
    refine ⟨_, 1, .op _ _, ⟨h.reg, h.pos, h.cat, ?_, h.out, h.scr, h.ih⟩, hih, by omega⟩
    show (if ŝ.ch < ŝ.cat.length then ŝ.ch + 1 else ŝ.ch)
      = (if s.ch < s.cat.length then s.ch + 1 else s.ch)
    rw [h.ch, h.cat]
  | catW b =>
    refine ⟨_, 1, .op _ _, ⟨h.reg, h.pos, ?_, h.ch, h.out, h.scr, h.ih⟩, hih, by omega⟩
    show ŝ.cat.set ŝ.ch b = s.cat.set s.ch b
    rw [h.cat, h.ch]
  | emit b =>
    refine ⟨_, 1, .op _ _, ⟨h.reg, h.pos, h.cat, h.ch, ?_, h.scr, h.ih⟩, hih, by omega⟩
    show ŝ.out ++ [b] = s.out ++ [b]
    rw [h.out]

theorem sim (hW : y.length + 2 ≤ 2 ^ W) (hR : ReaderOK R E Rd w y W B) {P : Prog R}
    {s s' : St R} {t : ℕ} (hE : Exec y W P s s' t) :
    ∀ ŝ : St (R + (E + 2)), VRel w W s ŝ → s.ih ≤ y.length + 1 →
      ∃ ŝ' t', Exec w W (tr Rd P) ŝ ŝ' t' ∧ VRel w W s' ŝ' ∧ s'.ih ≤ y.length + 1 ∧
        t' ≤ 3 * (B + 1) * t := by
  induction hE with
  | skip s =>
    intro ŝ h hih
    exact ⟨ŝ, 0, .skip _, h, hih, by omega⟩
  | op o s =>
    intro ŝ h hih
    obtain ⟨ŝ', t', he, hv, hi, ht⟩ := op_sim hW hR o h hih
    exact ⟨ŝ', t', he, hv, hi, by omega⟩
  | @seq p q s s₁ s₂ t₁ t₂ _ _ ih₁ ih₂ =>
    intro ŝ h hih
    obtain ⟨ŝ₁, t₁', he₁, hv₁, hi₁, ht₁⟩ := ih₁ ŝ h hih
    obtain ⟨ŝ₂, t₂', he₂, hv₂, hi₂, ht₂⟩ := ih₂ ŝ₁ hv₁ hi₁
    have e : 3 * (B + 1) * (t₁ + t₂) = 3 * (B + 1) * t₁ + 3 * (B + 1) * t₂ := by ring
    exact ⟨ŝ₂, _, .seq he₁ he₂, hv₂, hi₂, by omega⟩
  | @iteT c p q s s' t hc _ ih =>
    intro ŝ h hih
    obtain ⟨ŝ₀, t₀, he₀, hv₀, ht₀, hev⟩ := cond_sim hR c h hih
    obtain ⟨ŝ₁, t₁', he₁, hv₁, hi₁, ht₁⟩ := ih ŝ₀ hv₀ hih
    have e : 3 * (B + 1) * (t + 1) = 3 * (B + 1) * t + 3 * (B + 1) := by ring
    exact ⟨ŝ₁, _, .seq he₀ (.iteT (hev.trans hc) he₁), hv₁, hi₁, by omega⟩
  | @iteF c p q s s' t hc _ ih =>
    intro ŝ h hih
    obtain ⟨ŝ₀, t₀, he₀, hv₀, ht₀, hev⟩ := cond_sim hR c h hih
    obtain ⟨ŝ₁, t₁', he₁, hv₁, hi₁, ht₁⟩ := ih ŝ₀ hv₀ hih
    have e : 3 * (B + 1) * (t + 1) = 3 * (B + 1) * t + 3 * (B + 1) := by ring
    exact ⟨ŝ₁, _, .seq he₀ (.iteF (hev.trans hc) he₁), hv₁, hi₁, by omega⟩
  | @loopF c p s hc =>
    intro ŝ h hih
    obtain ⟨ŝ₀, t₀, he₀, hv₀, ht₀, hev⟩ := cond_sim hR c h hih
    exact ⟨ŝ₀, _, .seq he₀ (.loopF (hev.trans hc)), hv₀, hih, by omega⟩
  | @loopT c p s s₁ s₂ t₁ t₂ hc _ _ ih₁ ih₂ =>
    intro ŝ h hih
    obtain ⟨ŝ₀, t₀, he₀, hv₀, ht₀, hev⟩ := cond_sim hR c h hih
    obtain ⟨ŝ₁, t₁', he₁, hv₁, hi₁, ht₁⟩ := ih₁ ŝ₀ hv₀ hih
    obtain ⟨ŝ₂, t₂', he₂, hv₂, hi₂, ht₂⟩ := ih₂ ŝ₁ hv₁ hi₁
    change Exec w W (.seq (prep Rd c) (.loop (tcond E c) (.seq (tr Rd p) (prep Rd c)))) ŝ₁ ŝ₂ t₂'
      at he₂
    cases he₂ with
    | seq ha hb =>
      have e : 3 * (B + 1) * (t₁ + t₂ + 1)
          = 3 * (B + 1) * t₁ + 3 * (B + 1) * t₂ + 3 * (B + 1) := by ring
      exact ⟨ŝ₂, _, .seq he₀ (.loopT (hev.trans hc) (.seq he₁ ha) hb), hv₂, hi₂, by omega⟩

end

end VirtIn

theorem solution (R E : ℕ) (P : CatalyticMatching.Impl.Prog R)
    (Rd : CatalyticMatching.Impl.Prog (R + (E + 2))) :
    ∃ (P' : CatalyticMatching.Impl.Prog (R + (E + 2))) (A : ℕ),
      ∀ (w y : List Bool) (W B : ℕ), y.length + 2 ≤ 2 ^ W →
        CatalyticNC2.ReaderOK R E Rd w y W B →
        ∀ (s s' : CatalyticMatching.Impl.St R) (t : ℕ)
          (ŝ : CatalyticMatching.Impl.St (R + (E + 2))),
          CatalyticNC2.VRel w W s ŝ → s.ih ≤ y.length + 1 →
          CatalyticMatching.Impl.Exec y W P s s' t →
          ∃ (ŝ' : CatalyticMatching.Impl.St (R + (E + 2))) (t' : ℕ),
            CatalyticMatching.Impl.Exec w W P' ŝ ŝ' t' ∧ CatalyticNC2.VRel w W s' ŝ' ∧
            t' ≤ A * (B + 1) * (t + 1) := by
  refine ⟨VirtIn.tr Rd P, 3, ?_⟩
  intro w y W B hW hR s s' t ŝ h hih hE
  obtain ⟨ŝ', t', he, hv, _, ht⟩ := VirtIn.sim hW hR hE ŝ h hih
  have e : 3 * (B + 1) * (t + 1) = 3 * (B + 1) * t + 3 * (B + 1) := by ring
  exact ⟨ŝ', t', he, hv, by omega⟩
