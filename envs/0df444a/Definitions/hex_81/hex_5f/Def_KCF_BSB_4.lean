-- Prove2me | Definitions.hex_81.hex_5f.Def_KCF_BSB_4
-- name    : KCF_BSB_4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:05:41.775006+00:00
-- url     : https://prove2.me/theorems/815f3182-ebf7-4563-90d8-09ac93bb6bef
-- title:
--   List bootstrap (Theorem 5.1), part 4: trial routine and its success probability
-- statement:
--   Part 4 of 7 of the machine-checked proof of the list-to-list bootstrap (Theorem 5.1, Algorithm 2). This part contains the trial routine of Algorithm 2 (seed call, constellation, palette split, star selection, two-block call) with its probabilistic Hoare triple and the estimate of its success probability.
--
--   Together the seven parts prove that, given a bounded-degree list-colouring solver running in $O^*(C^n)$ time with $C<2$, a two-block solver running in $O^*(2^{n-|A_Q|}+2^{n-|B_R|})$ time, and a seed solver running in $O^*(C_S^n)$ time with $C_S<2$, there is $\varepsilon>0$ such that $k$-list colouring is decided by a randomized RAM program in $O^*((2-\varepsilon)^n)$ time with one-sided error $e^{-n}$.
--
--   **Formalization Note** Programs are programs of the integer RAM `CongruencyTU`; this file bundles definitions with the supporting lemmas they need and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_be.hex_2a.Def_KCF_BSB_3

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def PALB : St := .seq (IEQ 175 (.mod (.v 170) (.c 4)) (.c 3))
  (.seq (.wr (.add (.v 72) (.v 174)) (.v 175)) (.asg 170 (.div (.v 170) (.c 4))))
def PALD : St := St.forL 174 (.v 42) PALB
def PALS : PS := .seq (.st (.asg 173 (.mul (.c 2) (.v 42)))) (.seq (SAMPB 170 171 172 173) (.st PALD))

def XPL (a : ℕ) : Prop := 170 ≤ a ∧ a ≤ 175

noncomputable def palSt (I : ListInstance) (σ : ℕ → ℤ) (y : ℕ) : ℕ → ℤ := fun a =>
  if zArr I 12 ≤ a ∧ a < zArr I 12 + DC I then (if dig y (a - zArr I 12) = 3 then 1 else 0) else σ a

def TPALB : ℕ := cIEQ (.mod (.v 170) (.c 4)) (.c 3) + ((Ex.add (.v 72) (.v 174)).size + (Ex.v 175).size + 1 +
  ((Ex.div (.v 170) (.c 4)).size + 1))

noncomputable def CPALS (D : ℕ) : ℕ :=
  ((Ex.mul (.c 2) (.v 42)).size + 1) + ((2 + forCost (2 * D) 1 (2 + 6)) + forCost D 1 TPALB)

theorem slot12_not_CWa (I : ListInstance) (a : ℕ) (h1 : zArr I 12 ≤ a) (h2 : a < zArr I 12 + zS I) :
    ¬ CWa I a := by
  have hzs : zS I = zL I + 2 := rfl
  have h9 := zArr_disj I 9 12 (by norm_num)
  have h15 := zArr_disj I 12 15 (by norm_num)
  have hc := slot_not_CPa I 12 (Or.inr ⟨by norm_num, by norm_num⟩) a h1 h2
  have := zArr_ge I 12
  unfold CWa Slot; rintro (h | h | h | h)
  · exact hc h
  all_goals omega

theorem xpl_not_CWa (I : ListInstance) (a : ℕ) (h : XPL a) : ¬ CWa I a := by
  have hc := reg_not_CPa I a (by unfold XPL at h; omega) (by unfold XPL at h; omega)
  have := zArr_ge I 9; have := zArr_ge I 15
  unfold CWa Slot; unfold XPL at h; rintro (h' | h' | h' | h')
  · exact hc h'
  all_goals omega

section
variable {I : ListInstance} {W : ℕ}

theorem pald_ht (σ1 : ℕ → ℤ) (hB : Base I σ1) (hWk : WOK I W) (hDW : 2 * DC I + 2 < W) (y : ℕ)
    (hy : y < 4 ^ DC I) (h170 : σ1 170 = y) :
    SHT W PALD (· = σ1) (fun σ => ∀ a, ¬ XPL a → σ a = palSt I σ1 y a) (forCost (DC I) 1 TPALB) := by
  unfold WOK at hWk
  have hW0 : W ≠ 0 := by omega
  have hD := DC_le_NE I
  have hNE := NE_le_zL I
  have hzs : zS I = zL I + 2 := rfl
  have l12 := zArr_lt I 12 (by norm_num)
  have g12 := zArr_ge I 12
  have hDz : DC I < zS I := by omega
  have c42 : σ1 42 = DC I := hB.h42
  have c72 : σ1 72 = zArr I 12 := hB.hR.hG.harr 12 (by norm_num)
  have h4D : (4 : ℕ) ^ DC I < 2 ^ W := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hDW' : DC I + 2 < 2 ^ W := by
    have := Nat.lt_two_pow_self (n := W); omega
  let X : ℕ → Prop := fun a => XPL a ∨ (zArr I 12 ≤ a ∧ a < zArr I 12 + DC I)
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => Fr X σ1 σ ∧ σ 170 = ((y / 4 ^ j : ℕ) : ℤ) ∧
    ∀ c < j, σ (zArr I 12 + c) = if dig y c = 3 then 1 else 0
  have hX42 : ¬ X 42 := by simp only [X, XPL]; omega
  have hX72 : ¬ X 72 := by simp only [X, XPL]; omega
  have hloop := SHT.forL (W := W) (i := 174) (hi := .v 42) (body := PALB) (P := (· = σ1)) (DC I) Inv
    (Tb := TPALB) (by norm_num) (by simp [Ex.depth]) hDW'
    (fun σ e => by
      subst e
      refine ⟨fun a ha => by rw [Function.update_of_ne (fun e => ha (Or.inl (by rw [e]; simp [XPL])))], ?_,
        fun c hc => absurd hc (Nat.not_lt_zero _)⟩
      rw [Function.update_of_ne (by norm_num), h170]; simp)
    (fun j σ _ hI => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hI.1 42 hX42, c42]⟩)
    (fun j σ z hI => ⟨hI.1.upd 174 z (Or.inl (by simp [XPL])),
      by rw [Function.update_of_ne (by norm_num)]; exact hI.2.1,
      fun c hc => by rw [Function.update_of_ne (by omega)]; exact hI.2.2 c hc⟩)
    (fun j hj => by
      apply SHT.of_forall''
      rintro σ ⟨⟨hF, hx, hc⟩, h174⟩
      have d72 : σ 72 = zArr I 12 := by rw [hF 72 hX72, c72]
      have hyj : y / 4 ^ j < 2 ^ W := lt_of_le_of_lt (Nat.div_le_self _ _) (hy.trans h4D)
      set v : ℤ := if Ex.eval σ (.mod (.v 170) (.c 4)) = Ex.eval σ (.c 3) then 1 else 0 with hv
      have hvd : v = if dig y j = 3 then 1 else 0 := by
        rw [hv]; simp only [Ex.eval, hx, dig]
        have : ((y / 4 ^ j : ℕ) : ℤ) % 4 = ((y / 4 ^ j % 4 : ℕ) : ℤ) := by push_cast; rfl
        rw [this]; congr 1; apply propext; constructor <;> intro h <;> omega
      have e1 := ieq_ht (W := W) 175 (.mod (.v 170) (.c 4)) (.c 3) (by norm_num) (by simp [Ex.depth])
        (by simp [Ex.depth]) σ ⟨⟨by simp [Ex.ok], by simp [Ex.ok]; omega, by
          simp only [Ex.eval, hx]
          have : (0 : ℤ) ≤ ((y / 4 ^ j : ℕ) : ℤ) % 4 := Int.emod_nonneg _ (by norm_num)
          have : ((y / 4 ^ j : ℕ) : ℤ) % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
          omega⟩, by simp [Ex.ok]; omega⟩ hW0
      set σa := Function.update σ 175 v with hσa
      have a72 : σa 72 = zArr I 12 := by rw [hσa, Function.update_of_ne (by norm_num), d72]
      have a174 : σa 174 = j := by rw [hσa, Function.update_of_ne (by norm_num), h174]
      have a175 : σa 175 = v := by rw [hσa, Function.update_self]
      have hadr : Ex.eval σa (.add (.v 72) (.v 174)) = ((zArr I 12 + j : ℕ) : ℤ) := by
        simp only [Ex.eval, a72, a174]; push_cast; ring
      have e2 := wrE (W := W) (.add (.v 72) (.v 174)) (.v 175) σa (by simp [Ex.depth]) (by simp [Ex.depth])
        ⟨by simp [Ex.ok], by simp [Ex.ok], by
          simp only [Ex.eval, a72, a174]
          rw [show ((zArr I 12 : ℕ) : ℤ) + (j : ℤ) = ((zArr I 12 + j : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]; omega⟩ (by simp [Ex.ok]) (by rw [hadr]; omega)
      rw [hadr] at e2
      simp only [Int.toNat_natCast] at e2
      set σb := Function.update σa (zArr I 12 + j) (Ex.eval σa (.v 175)) with hσb
      have b170 : σb 170 = ((y / 4 ^ j : ℕ) : ℤ) := by
        rw [hσb, Function.update_of_ne (by omega), hσa, Function.update_of_ne (by norm_num), hx]
      have e3 := asgE (W := W) 170 (.div (.v 170) (.c 4)) σb (by simp [Ex.depth]) (by norm_num)
        ⟨by simp [Ex.ok], by simp [Ex.ok]; omega, by
          simp only [Ex.eval, b170]
          have : ((y / 4 ^ j : ℕ) : ℤ) / 4 = ((y / 4 ^ j / 4 : ℕ) : ℤ) := by push_cast; rfl
          rw [this, Int.natAbs_natCast]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hyj⟩
      refine (seqE e1 (seqE e2 e3)).mono (fun _ h => h) (fun σ' e => ?_) le_rfl
      rw [e]
      refine ⟨⟨fun a ha => ?_, ?_, fun c hc' => ?_⟩, ?_⟩
      · rw [Function.update_of_ne (fun e => ha (Or.inl (by rw [e]; simp [XPL])))]
        rw [hσb, Function.update_of_ne (fun e => ha (Or.inr ⟨by omega, by omega⟩))]
        rw [hσa, Function.update_of_ne (fun e => ha (Or.inl (by rw [e]; simp [XPL])))]
        exact hF a ha
      · simp only [Function.update_self, Ex.eval, b170]
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; push_cast; rfl
      · rw [Function.update_of_ne (by omega)]
        by_cases hcj : c = j
        · subst hcj; rw [hσb, Function.update_self]; simp only [Ex.eval, a175, hvd]
        · rw [hσb, Function.update_of_ne (by omega), hσa, Function.update_of_ne (by omega)]
          exact hc c (by omega)
      · rw [Function.update_of_ne (by norm_num), hσb, Function.update_of_ne (by omega), a174])
  refine hloop.mono (fun _ h => h) (fun σ ⟨⟨hF, _, hc⟩, _⟩ => fun a ha => ?_) le_rfl
  simp only [palSt]
  by_cases hs : zArr I 12 ≤ a ∧ a < zArr I 12 + DC I
  · rw [if_pos hs]
    have := hc (a - zArr I 12) (by omega)
    rw [show zArr I 12 + (a - zArr I 12) = a by omega] at this; exact this
  · rw [if_neg hs]; exact hF a (fun h => h.elim ha hs)

theorem pals_ht (σ0 : ℕ → ℤ) (hB : Base I σ0) (hWk : WOK I W) (hDW : 2 * DC I + 2 < W)
    (f : (ℕ → ℤ) → ℝ) (hf : Inv16 f) (hfX : ∀ σ σ', (∀ a, ¬ XPL a → σ a = σ' a) → f σ = f σ') :
    PSHT W PALS (· = σ0) (fun σ => ∃ y, y < 4 ^ DC I ∧ ∀ a, ¬ XPL a → σ a = palSt I σ0 y a) f
      (fun _ => (∑ y ∈ Finset.range (4 ^ DC I), f (palSt I σ0 y)) / 4 ^ DC I) (0 + (2 * DC I + 0))
      (CPALS (DC I)) := by
  have hWk' := hWk; unfold WOK at hWk'
  have hW0 : W ≠ 0 := by omega
  have c42 : σ0 42 = DC I := hB.h42
  have h4D : (4 : ℕ) ^ DC I = 2 ^ (2 * DC I) := by rw [pow_mul]; norm_num
  have h2D : 2 * DC I + 2 < 2 ^ W := by have := Nat.lt_two_pow_self (n := W); omega
  let f' : (ℕ → ℤ) → ℝ := fun σ => f (palSt I σ0 (σ 170).toNat)
  have hf' : Inv16 f' := fun r r' hA => by simp only [f']; rw [hA 170 (by norm_num)]
  have hf'S : ∀ σ σ', σ 170 = σ' 170 → f' σ = f' σ' := fun σ σ' h => by simp only [f']; rw [h]
  set σA := Function.update σ0 173 ((2 * DC I : ℕ) : ℤ) with hσA

  have s3 : PSHT W (.st PALD)
      (fun σ => ∃ σa, σa = σA ∧ (∀ a, a ≠ 170 → a ≠ 171 → a ≠ 172 → σ a = σa a) ∧
        0 ≤ σ 170 ∧ σ 170 < 2 ^ (2 * DC I))
      (fun σ => ∃ y, y < 4 ^ DC I ∧ ∀ a, ¬ XPL a → σ a = palSt I σ0 y a) f f' 0
      (forCost (DC I) 1 TPALB) := by
    apply PSHT.st _ hf hf'
    rintro σ ⟨σa, rfl, hfr, hx0, hx1⟩
    have hF : Fr XPL σ0 σ := fun a ha => by
      rw [hfr a (fun e => ha (by rw [e]; simp [XPL])) (fun e => ha (by rw [e]; simp [XPL]))
        (fun e => ha (by rw [e]; simp [XPL])), hσA, Function.update_of_ne (fun e => ha (by rw [e]; simp [XPL]))]
    have hB' : Base I σ := Base.fr I hB hF (fun a ha => fun hb => reg_not_CPa I a (by unfold XPL at ha; omega)
      (by unfold XPL at ha; omega) (Or.inl hb))
    set y := (σ 170).toNat with hyd
    have hy : y < 4 ^ DC I := by
      have : ((2 : ℤ) ^ (2 * DC I)) = ((2 ^ (2 * DC I) : ℕ) : ℤ) := by push_cast; rfl
      rw [h4D]; omega
    have h170 : σ 170 = y := by omega
    refine (pald_ht σ hB' hWk hDW y hy h170).mono (fun _ h => h) (fun σ' h => ?_) le_rfl
    have hpal : ∀ a, ¬ XPL a → σ' a = palSt I σ0 y a := fun a ha => by
      rw [h a ha]; simp only [palSt]
      by_cases hs : zArr I 12 ≤ a ∧ a < zArr I 12 + DC I
      · rw [if_pos hs, if_pos hs]
      · rw [if_neg hs, if_neg hs]; exact hF a ha
    refine ⟨⟨y, hy, hpal⟩, le_of_eq ?_⟩
    simp only [f']; rw [← hyd]
    exact hfX _ _ (fun a ha => (hpal a ha).symm)

  have s2 := samp_ht (W := W) 170 171 172 173 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ (2 * DC I) hDW
    (· = σA) (fun σ h => by rw [h, hσA, Function.update_self]) f' hf'
    (fun σ z => hf'S _ _ (by rw [Function.update_of_ne (by norm_num)]))
    (fun σ z => hf'S _ _ (by rw [Function.update_of_ne (by norm_num)]))
  have s1 : PSHT W (.st (.asg 173 (.mul (.c 2) (.v 42)))) (· = σ0) (· = σA)
      (fun σ => avgP f' 170 (2 * DC I) (Function.update σ 170 0))
      (fun _ => (∑ y ∈ Finset.range (4 ^ DC I), f (palSt I σ0 y)) / 4 ^ DC I) 0
      ((Ex.mul (.c 2) (.v 42)).size + 1) := by
    apply PSHT.st _ (fun r r' hA => by
        simp only [avgP, f', Function.update_self, Function.update_idem]) (Inv16.const _)
    intro σ1 e; rw [e]
    refine (asgE (W := W) 173 (.mul (.c 2) (.v 42)) σ0 (by simp [Ex.depth]) (by norm_num)
      ⟨by simp [Ex.ok]; omega, by simp [Ex.ok], by simp only [Ex.eval, c42]; omega⟩).mono (fun _ h => h)
      (fun σ e => ⟨by rw [e, hσA]; simp [Ex.eval, c42], le_of_eq ?_⟩) le_rfl
    rw [e, avgP_upd0]
    simp only [f', Function.update_self, Int.toNat_natCast]
    rw [← h4D]
    congr 1
    rw [pow_mul]; norm_num
  refine (PSHT.seq s1 (PSHT.seq s2 s3)).mono (fun _ h => h) (fun _ h => h) hf hf (Inv16.const _)
    (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl (by simp [CPALS])

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def PALr (e : Ex) : Ex := .rd (.add (.v 72) e)
def AFr (e : Ex) : Ex := .rd (.add (.v 68) e)

def BRI : St := .seq (IEQ 179 (EOr (.v 177)) (.v 176))
  (.asg 179 (.mul (.v 179) (.sub (.c 1) (PALr (RKr (.v 177))))))
def BRV : St := .seq (SUML 177 178 179 (.v 41) BRI) (IEQ 175 (.v 178) (.c 0))
def BRP : St := MAPL 176 175 (.v 40) (.v 68) BRV

def CONST0 (b : ℕ) : St := MAPL 180 181 (.v 40) (.v b) (.asg 181 (.c 0))
def KEPS : St := MAPL 180 181 (.v 41) (.v 71)
  (.asg 181 (.sub (.c 1) (.mul (AFr (EOr (.v 180))) (PALr (RKr (.v 180))))))

def XBR (a : ℕ) : Prop := 175 ≤ a ∧ a ≤ 179

def TBRI : ℕ := cIEQ (EOr (.v 177)) (.v 176) + ((Ex.mul (.v 179) (.sub (.c 1) (PALr (RKr (.v 177))))).size + 1)
def CBRP (n NE : ℕ) : ℕ := forCost n 1 ((2 + forCost NE 1 (TBRI + 4) + cIEQ (.v 178) (.c 0)) + (1 + 4))
def CCONST0 (n : ℕ) : ℕ := forCost n 1 (((Ex.c 0).size + 1) + (1 + 4))
def CKEPS (NE : ℕ) : ℕ :=
  forCost NE 1 (((Ex.sub (.c 1) (.mul (AFr (EOr (.v 180))) (PALr (RKr (.v 180))))).size + 1) + (1 + 4))

structure PC (I : ListInstance) (inW : ℕ → Prop) (W : ℕ) (R : ℕ → Prop) (σ : ℕ → ℤ) : Prop where
  hC : CP I inW W σ
  hPAL : ∀ c, c < DC I → σ (zArr I 12 + c) = if R c then 1 else 0

theorem PC.fr {I : ListInstance} {inW : ℕ → Prop} {W : ℕ} {R : ℕ → Prop} {σ0 σ : ℕ → ℤ}
    (h : PC I inW W R σ0) {X : ℕ → Prop} (hf : Fr X σ0 σ) (hX : ∀ a, X a → ¬ CPa I a)
    (h12 : ∀ a, X a → a < zArr I 12 ∨ zArr I 12 + zS I ≤ a) : PC I inW W R σ := by
  have hD := DC_le_NE I; have hNE := NE_le_zL I; have hzs : zS I = zL I + 2 := rfl
  refine ⟨h.hC.fr hf hX, fun c hc => ?_⟩
  rw [hf _ (fun hx => by have := h12 _ hx; omega)]; exact h.hPAL c hc

theorem val_colSet (I : ListInstance) (e : ℕ) (he : e < NE I) : val I e ∈ colSet I := by
  obtain ⟨_, h1, h2, h3⟩ := own_ent I e he
  rw [h3]; exact colN_colSet I _ _ (by omega)

theorem brSum_iff (I : ListInstance) (R : ℕ → Prop) (u : ℕ) (hu : u < I.n) :
    (∑ e ∈ Finset.range (NE I), (if own I e = u ∧ ¬ R (rk I (val I e)) then (1 : ℤ) else 0)) = 0 ↔
      ∀ c ∈ LN I u, R (rk I c) := by
  rw [sum_ind_card', Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h c hc
    obtain ⟨t, ht, rfl⟩ := colN_surj' I u c hc
    have he := ent_lt (I := I) u t hu ht
    obtain ⟨h1, h2⟩ := ents_at I u t hu ht
    by_contra hR
    exact h (Finset.mem_range.mpr he) ⟨h2, by rw [h1]; exact hR⟩
  · intro h e he ⟨h1, h2⟩
    obtain ⟨_, hle, hlt, hval⟩ := own_ent I e (Finset.mem_range.mp he)
    apply h2; rw [hval]
    apply h; rw [h1] at hle hlt ⊢; exact colN_mem' I u _ (by omega)

section
variable {I : ListInstance} {inW : ℕ → Prop} {W : ℕ} {R : ℕ → Prop}

theorem pal_eval {σ : ℕ → ℤ} (h : PC I inW W R σ) (e : Ex) (c : ℕ) (he : e.ok W σ) (hc : e.eval σ = c)
    (hcD : c < DC I) : (PALr e).ok W σ ∧ (PALr e).eval σ = if R c then 1 else 0 := by
  have hD := DC_le_NE I; have hNE := NE_le_zL I
  have := rdE_eval h.hC 12 (by norm_num) 72 (h.hC.regs.2 12 (by norm_num)) (by norm_num) e c he hc (by omega)
  exact ⟨this.1, by rw [PALr, this.2]; exact h.hPAL c hcD⟩

theorem bri_ht {σ : ℕ → ℤ} (h : PC I inW W R σ) (u e : ℕ) (hu : u < I.n) (he : e < NE I) (h176 : σ 176 = u)
    (h177 : σ 177 = e) :
    SHT W BRI (· = σ) (· = Function.update σ 179 (if own I e = u ∧ ¬ R (rk I (val I e)) then 1 else 0)) TBRI := by
  have hW := h.hC.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hNE := NE_le_zL I
  have oO := rdA_eval h.hC 2 (by norm_num) 62 (h.hC.regs.2 2 (by norm_num)) (by norm_num) 177 e (by norm_num) h177 (by omega)
  have eO : (EOr (.v 177)).eval σ = (own I e : ℤ) := by rw [EOr, oO.2]; exact h.hC.hB.hR.hEO e he
  have e1 := ieq_ht (W := W) 179 (EOr (.v 177)) (.v 176) (by norm_num) (by simp [EOr, Ex.depth]) (by simp [Ex.depth]) σ
    ⟨oO.1, by simp [Ex.ok]⟩ hW0
  set σ1 := Function.update σ 179 (if (EOr (.v 177)).eval σ = (Ex.v 176).eval σ then 1 else 0) with hσ1
  have hfr : Fr (fun a => a = 179) σ σ1 := fun a ha => Function.update_of_ne ha _ _
  have h1 : PC I inW W R σ1 := h.fr hfr (fun a ha => by rw [ha]; exact reg_not_CPa I 179 (by norm_num) (by norm_num))
    (fun a ha => by rw [ha]; have := zArr_ge I 12; omega)
  have oR := rdA_eval h1.hC 5 (by norm_num) 65 (h1.hC.regs.2 5 (by norm_num)) (by norm_num) 177 e (by norm_num)
    (by rw [hfr 177 (by norm_num), h177]) (by omega)
  have eR : (RKr (.v 177)).eval σ1 = (rk I (val I e) : ℤ) := by rw [RKr, oR.2]; exact h1.hC.hB.hRK e he
  have hcD := rk_lt_DC I _ (val_colSet I e he)
  obtain ⟨oP, eP⟩ := pal_eval h1 (RKr (.v 177)) _ oR.1 eR hcD
  have c179 : σ1 179 = if own I e = u then 1 else 0 := by
    rw [hσ1, Function.update_self]; simp only [eO, Ex.eval, h176]
    by_cases hh : own I e = u <;> simp [hh]
  have e2 := asgE (W := W) 179 (.mul (.v 179) (.sub (.c 1) (PALr (RKr (.v 177))))) σ1
    (by simp [PALr, RKr, Ex.depth]) (by norm_num) ⟨by simp [Ex.ok], ⟨by simp [Ex.ok]; omega, oP, by
      simp only [Ex.eval, eP]; split_ifs <;> simp <;> omega⟩, by
      simp only [Ex.eval, eP, c179]; split_ifs <;> simp <;> omega⟩
  have hv : Ex.eval σ1 (.mul (.v 179) (.sub (.c 1) (PALr (RKr (.v 177))))) =
      (if own I e = u ∧ ¬ R (rk I (val I e)) then 1 else 0) := by
    simp only [Ex.eval, eP, c179]
    by_cases a : own I e = u <;> by_cases b : R (rk I (val I e)) <;> simp [a, b]
  refine (seqE e1 e2).mono (fun _ h => h) (fun σ' e' => ?_) le_rfl
  rw [e', hv, hσ1, Function.update_idem]

theorem brp_ht (σ0 : ℕ → ℤ) (h : PC I inW W R σ0) :
    SHT W BRP (· = σ0) (fun σ => Fr (fun a => XBR a ∨ Slot I 8 a) σ0 σ ∧
      AH I σ 8 I.n (fun u => if (∀ c ∈ LN I u, R (rk I c)) then 1 else 0)) (CBRP I.n (NE I)) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hn := n_lt_zL I
  have hNE := NE_le_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g8 := zArr_ge I 8
  have l8 := zArr_lt I 8 (by norm_num)
  have hm := map_ht (W := W) 176 175 (.v 40) (.v 68) BRV XBR σ0 I.n (zArr I 8)
    (fun u => if (∀ c ∈ LN I u, R (rk I c)) then 1 else 0) (2 + forCost (NE I) 1 (TBRI + 4) + cIEQ (.v 178) (.c 0))
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (fun a ha => by unfold XBR at ha; omega) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 40 (by simp only [XBR]; omega), h.hC.regs.1],
      by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 68 (by simp only [XBR]; omega), h.hC.regs.2 8 (by norm_num)]⟩)
    (by omega) (by omega) (by omega)
    (fun u hu σ1 hf h176 => by
      have h1 : PC I inW W R σ1 := h.fr hf (fun a ha => by
          rcases ha with ha | ha
          · unfold XBR at ha; exact reg_not_CPa I a (by omega) (by omega)
          · exact slot_not_CPa I 8 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 (by omega))
        (fun a ha => by
          have := zArr_ge I 12
          rcases ha with ha | ha
          · unfold XBR at ha; omega
          · have := zArr_disj I 8 12 (by norm_num); omega)
      have hs := sum_ht (W := W) 177 178 179 (.v 41) BRI (fun a => XBR a ∧ a ≠ 176) σ1 (NE I)
        (fun e => if own I e = u ∧ ¬ R (rk I (val I e)) then 1 else 0) TBRI (by norm_num) (by norm_num)
        (by norm_num) ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
        ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ (by norm_num) (by norm_num) (by simp [Ex.depth])
        (fun σ2 hf2 => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf2 41 (by simp only [XBR]; omega),
          h1.hC.hB.hR.h41]⟩)
        (by omega) (fun j hj => by
          have := sum_ind_abs (NE I) (j + 1) (fun e => own I e = u ∧ ¬ R (rk I (val I e))); omega)
        (fun e he σ2 hf2 h177 => by
          have h2 : PC I inW W R σ2 := h1.fr hf2 (fun a ha => by
              unfold XBR at ha; exact reg_not_CPa I a (by omega) (by omega))
            (fun a ha => by unfold XBR at ha; have := zArr_ge I 12; omega)
          have h176' : σ2 176 = u := by rw [hf2 176 (by simp only [XBR]; omega), h176]
          refine (bri_ht h2 u e hu he h176' h177).mono (fun _ h => h) (fun σ' e' => ?_) le_rfl
          rw [e']
          refine ⟨fun a ha => ?_, by simp⟩
          rw [Function.update_of_ne (fun e'' => ha (by rw [e'']; simp [XBR]))])
      refine SHT.seq hs ?_
      apply SHT.of_forall''
      rintro σ2 ⟨hf2, h178⟩
      refine (ieq_ht (W := W) 175 (.v 178) (.c 0) (by norm_num) (by simp [Ex.depth]) (by simp [Ex.depth]) σ2
        ⟨by simp [Ex.ok], by simp [Ex.ok]⟩ hW0).mono (fun _ h => h) (fun σ' e' => ⟨fun a ha => ?_, ?_⟩) le_rfl
      · rw [e', Function.update_of_ne (fun h' => ha ⟨by rw [h']; simp [XBR], by rw [h']; norm_num⟩)]
        exact hf2 a (fun h' => ha ⟨h'.1, h'.2⟩)
      · rw [e', Function.update_self]
        simp only [Ex.eval, h178]
        have := brSum_iff I R u hu
        by_cases hq : ∀ c ∈ LN I u, R (rk I c)
        · rw [if_pos (this.mpr hq), if_pos hq]
        · rw [if_neg (fun h' => hq (this.mp h')), if_neg hq])
  refine hm.mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => hf a (fun h' => ha (by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, by omega⟩)), fun j hj => hv j hj⟩) le_rfl

theorem const0_ht (σ0 : ℕ → ℤ) (h : CP I inW W σ0) (t : ℕ) (ht : t = 8 ∨ t = 10) :
    SHT W (CONST0 (60 + t)) (· = σ0) (fun σ => Fr (fun a => (180 ≤ a ∧ a ≤ 181) ∨ Slot I t a) σ0 σ ∧
      AH I σ t I.n (fun _ => 0)) (CCONST0 I.n) := by
  have hW := h.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g8 := zArr_ge I t
  have l8 := zArr_lt I t (by omega)
  have hm := map_ht (W := W) 180 181 (.v 40) (.v (60 + t)) (.asg 181 (.c 0)) (fun a => 180 ≤ a ∧ a ≤ 181) σ0 I.n
    (zArr I t) (fun _ => 0) ((Ex.c 0).size + 1)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (fun a ha => by omega) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 40 (by omega), h.regs.1],
      by simp [Ex.ok]; omega, by simp only [Ex.eval]; rw [hf (60 + t) (by omega), h.regs.2 t (by omega)]⟩)
    (by omega) (by omega) (by omega)
    (fun u hu σ1 hf h180 => by
      refine (asgE (W := W) 181 (.c 0) σ1 (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])).mono
        (fun _ h => h) (fun σ' e => ⟨fun a ha => ?_, by rw [e]; simp [Ex.eval]⟩) le_rfl
      rw [e, Function.update_of_ne (fun h' => ha ⟨by omega, by omega⟩)])
  refine hm.mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => hf a (fun h' => ha (by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, by omega⟩)), fun j hj => hv j hj⟩) le_rfl

theorem keps_ht (σ0 : ℕ → ℤ) (h : PC I inW W R σ0) (AF : ℕ → Prop)
    (hAF : ∀ u, u < I.n → σ0 (zArr I 8 + u) = if AF u then 1 else 0) :
    SHT W KEPS (· = σ0) (fun σ => Fr (fun a => (180 ≤ a ∧ a ≤ 181) ∨ Slot I 11 a) σ0 σ ∧
      AH I σ 11 (NE I) (fun e => if AF (own I e) ∧ R (rk I (val I e)) then 0 else 1)) (CKEPS (NE I)) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hn := n_lt_zL I
  have hNE := NE_le_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g11 := zArr_ge I 11
  have l11 := zArr_lt I 11 (by norm_num)
  have hm := map_ht (W := W) 180 181 (.v 41) (.v 71)
    (.asg 181 (.sub (.c 1) (.mul (AFr (EOr (.v 180))) (PALr (RKr (.v 180))))))
    (fun a => 180 ≤ a ∧ a ≤ 181) σ0 (NE I) (zArr I 11)
    (fun e => if AF (own I e) ∧ R (rk I (val I e)) then 0 else 1)
    ((Ex.sub (.c 1) (.mul (AFr (EOr (.v 180))) (PALr (RKr (.v 180))))).size + 1)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (fun a ha => by omega) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 41 (by omega), h.hC.hB.hR.h41],
      by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 71 (by omega), h.hC.regs.2 11 (by norm_num)]⟩)
    (by omega) (by omega) (by omega)
    (fun e he σ1 hf h180 => by
      have h1 : PC I inW W R σ1 := h.fr hf (fun a ha => by
          rcases ha with ha | ha
          · exact reg_not_CPa I a (by omega) (by omega)
          · exact slot_not_CPa I 11 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 (by omega))
        (fun a ha => by
          rcases ha with ha | ha
          · have := zArr_ge I 12; omega
          · have := zArr_disj I 11 12 (by norm_num); omega)
      have g8 := zArr_ge I 8
      have d8 := zArr_disj I 8 11 (by norm_num)
      have l8 := zArr_lt I 8 (by norm_num)
      obtain ⟨hu, _, _, _⟩ := own_ent I e he
      have oO := rdA_eval h1.hC 2 (by norm_num) 62 (h1.hC.regs.2 2 (by norm_num)) (by norm_num) 180 e (by norm_num)
        h180 (by omega)
      have eO : (EOr (.v 180)).eval σ1 = (own I e : ℤ) := by rw [EOr, oO.2]; exact h1.hC.hB.hR.hEO e he
      have oA := rdE_eval h1.hC 8 (by norm_num) 68 (h1.hC.regs.2 8 (by norm_num)) (by norm_num) (EOr (.v 180))
        (own I e) oO.1 eO (by omega)
      have eA : (AFr (EOr (.v 180))).eval σ1 = if AF (own I e) then 1 else 0 := by
        rw [AFr, oA.2, hf _ (fun h' => by rcases h' with h' | h' <;> omega)]
        exact hAF _ hu
      have oR := rdA_eval h1.hC 5 (by norm_num) 65 (h1.hC.regs.2 5 (by norm_num)) (by norm_num) 180 e (by norm_num)
        h180 (by omega)
      have eR : (RKr (.v 180)).eval σ1 = (rk I (val I e) : ℤ) := by rw [RKr, oR.2]; exact h1.hC.hB.hRK e he
      obtain ⟨oP, eP⟩ := pal_eval h1 (RKr (.v 180)) _ oR.1 eR (rk_lt_DC I _ (val_colSet I e he))
      refine (asgE (W := W) 181 (.sub (.c 1) (.mul (AFr (EOr (.v 180))) (PALr (RKr (.v 180))))) σ1
        (by simp [AFr, PALr, RKr, EOr, Ex.depth]) (by norm_num)
        ⟨by simp [Ex.ok]; omega, ⟨oA.1, oP, by simp only [eA, eP]; split_ifs <;> simp <;> omega⟩, by
          simp only [Ex.eval, eA, eP]; split_ifs <;> simp <;> omega⟩).mono
        (fun _ h => h) (fun σ' e' => ⟨fun a ha => ?_, ?_⟩) le_rfl
      · rw [e', Function.update_of_ne (fun h' => ha ⟨by omega, by omega⟩)]
      · rw [e', Function.update_self]; simp only [Ex.eval, eA, eP]
        by_cases a : AF (own I e) <;> by_cases b : R (rk I (val I e)) <;> simp [a, b])
  refine hm.mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => hf a (fun h' => ha (by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, by omega⟩)), fun j hj => hv j hj⟩) le_rfl

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def MIDX : Ex := .add (.add (.mul (.v 184) (.v 57)) (.c 1)) (.v 187)
def MARK : St := St.forL 187 (.v 55) (.wr (.add (.v 68) (STr MIDX)) (.c 1))
def PICK : PS := .seq (SAMPB 184 185 186 40) (.st (.seq (.asg 184 (.mod (.v 184) (.v 48))) MARK))

def TMARK : ℕ := (Ex.add (.v 68) (STr MIDX)).size + (Ex.c 1).size + 1
def CPICK (n r : ℕ) : ℕ := (2 + forCost n 1 (2 + 6)) + (((Ex.mod (.v 184) (.v 48)).size + 1) + forCost r 1 TMARK)

noncomputable def leafSet (Wl : List ℕ) (r j : ℕ) : Finset ℕ :=
  (Finset.range r).image (fun s => Wl.getD (j * (r + 1) + 1 + s) 0)

def AFS (I : ListInstance) (A : Finset ℕ) (σ : ℕ → ℤ) : Prop :=
  ∀ u, u < I.n → σ (zArr I 8 + u) = if u ∈ A then 1 else 0

def XAF (I : ListInstance) (a : ℕ) : Prop := zArr I 8 ≤ a ∧ a < zArr I 8 + I.n

noncomputable def markSt (I : ListInstance) (A : Finset ℕ) (σ : ℕ → ℤ) : ℕ → ℤ := fun a =>
  if XAF I a then (if a - zArr I 8 ∈ A then 1 else 0) else σ a

theorem xaf_not_CWa (I : ListInstance) (a : ℕ) (h : XAF I a) : ¬ CWa I a := by
  have hn := n_lt_zL I; have hzs : zS I = zL I + 2 := rfl
  unfold XAF at h
  exact fun h' => by
    rcases h' with h' | h' | h' | h'
    · exact slot_not_CPa I 8 (Or.inr ⟨by norm_num, by norm_num⟩) a h.1 (by omega) h'
    · have := zArr_ge I 8; omega
    · unfold Slot at h'; have := zArr_disj I 8 9 (by norm_num); omega
    · unfold Slot at h'; have := zArr_disj I 8 15 (by norm_num); omega

theorem leafSet_sub (Wl : List ℕ) (r j : ℕ) (n : ℕ) (hlt : ∀ u ∈ Wl, u < n)
    (hj : (j + 1) * (r + 1) ≤ Wl.length) : leafSet Wl r j ⊆ Finset.range n := by
  intro u hu
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
  have hs' := Finset.mem_range.mp hs
  have hidx : j * (r + 1) + 1 + s < Wl.length := by nlinarith
  rw [Finset.mem_range, List.getD_eq_getElem _ _ hidx]
  exact hlt _ (List.getElem_mem _)

section
variable {I : ListInstance} {W : ℕ} {Wl : List ℕ}

theorem mark_ht (σ0 : ℕ → ℤ) (h : CW I Wl W σ0) (A : Finset ℕ) (hA : AFS I A σ0) (r j : ℕ)
    (hj : (j + 1) * (r + 1) ≤ Wl.length) (h184 : σ0 184 = j) (h55 : σ0 55 = r) (h57 : σ0 57 = r + 1) :
    SHT W MARK (· = σ0) (fun σ => Fr (fun a => a = 187 ∨ XAF I a) σ0 σ ∧ AFS I (A ∪ leafSet Wl r j) σ)
      (forCost r 1 TMARK) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hn := n_lt_zL I
  have hl := h.len_le
  have hzs : zS I = zL I + 2 := rfl
  have g8 := zArr_ge I 8
  have l8 := zArr_lt I 8 (by norm_num)
  have hrl : r + 1 ≤ Wl.length := by nlinarith
  let X : ℕ → Prop := fun a => a = 187 ∨ XAF I a
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun s σ => Fr X σ0 σ ∧
    AFS I (A ∪ (Finset.range s).image (fun s' => Wl.getD (j * (r + 1) + 1 + s') 0)) σ
  have hX : ∀ a, X a → ¬ CWa I a := fun a ha => by
    rcases ha with ha | ha
    · rw [ha]; exact reg_not_CWa I 187 (by norm_num) (by norm_num) (by norm_num)
    · exact xaf_not_CWa I a ha
  have hloop := SHT.forL (W := W) (i := 187) (hi := .v 55) (body := .wr (.add (.v 68) (STr MIDX)) (.c 1))
    (P := (· = σ0)) r Inv (Tb := TMARK) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ e => by
      subst e
      refine ⟨fun a ha => Function.update_of_ne (fun e => ha (Or.inl e)) _ _, fun u hu => ?_⟩
      rw [Function.update_of_ne (by omega), hA u hu]; simp)
    (fun s σ _ hI => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hI.1 55 (by simp [X, XAF]; omega), h55]⟩)
    (fun s σ z hI => ⟨hI.1.upd 187 z (Or.inl rfl), fun u hu => by
      rw [Function.update_of_ne (by omega)]; exact hI.2 u hu⟩)
    (fun s hs => by
      apply SHT.of_forall''
      rintro σ ⟨⟨hF, hAF⟩, h187⟩
      have hC : CW I Wl W σ := h.fr hF hX
      have idx_lt : j * (r + 1) + 1 + s < Wl.length := by nlinarith
      have c184 : σ 184 = j := by rw [hF 184 (by simp [X, XAF]; omega), h184]
      have c57 : σ 57 = r + 1 := by rw [hF 57 (by simp [X, XAF]; omega), h57]
      have eM : MIDX.eval σ = ((j * (r + 1) + 1 + s : ℕ) : ℤ) := by
        simp only [MIDX, Ex.eval, c184, c57, h187]; push_cast; ring
      have oM : MIDX.ok W σ := by
        simp only [MIDX, Ex.ok, Ex.eval, c184, c57, h187]
        refine ⟨⟨⟨by norm_num, by norm_num, ?_⟩, by simp; omega, ?_⟩, by norm_num, ?_⟩
        · rw [show ((j : ℤ) * ((r : ℤ) + 1)) = ((j * (r + 1) : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]; nlinarith
        · rw [show ((j : ℤ) * ((r : ℤ) + 1) + 1) = ((j * (r + 1) + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]; nlinarith
        · rw [show ((j : ℤ) * ((r : ℤ) + 1) + 1 + (s : ℤ)) = ((j * (r + 1) + 1 + s : ℕ) : ℤ) by
            push_cast; ring, Int.natAbs_natCast]; omega
      have oS := rdE_eval hC.hC 9 (by norm_num) 69 (hC.hC.regs.2 9 (by norm_num)) (by norm_num) MIDX _ oM eM
        (by omega)
      set u := Wl.getD (j * (r + 1) + 1 + s) 0 with hud
      have hu : u < I.n := by
        rw [hud, List.getD_eq_getElem _ _ idx_lt]; exact hC.hlt _ (List.getElem_mem _)
      have eS : (STr MIDX).eval σ = (u : ℤ) := by rw [STr, oS.2]; exact hC.hST _ idx_lt
      have hadr : Ex.eval σ (.add (.v 68) (STr MIDX)) = ((zArr I 8 + u : ℕ) : ℤ) := by
        simp only [Ex.eval]; rw [hC.hC.regs.2 8 (by norm_num)] ; rw [show Ex.eval σ (STr MIDX) = (u : ℤ) from eS]
        push_cast; ring
      refine (wrE (W := W) (.add (.v 68) (STr MIDX)) (.c 1) σ (by simp [MIDX, STr, Ex.depth])
        (by simp [Ex.depth]) ⟨by simp [Ex.ok], oS.1, by
          simp only [Ex.eval]; rw [hC.hC.regs.2 8 (by norm_num), show Ex.eval σ (STr MIDX) = (u : ℤ) from eS]
          rw [show ((zArr I 8 : ℕ) : ℤ) + (u : ℤ) = ((zArr I 8 + u : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]; omega⟩ (by simp [Ex.ok]; omega) (by rw [hadr]; omega)).mono
        (fun _ h => h) (fun σ' e => ?_) le_rfl
      rw [e, hadr, Int.toNat_natCast]
      refine ⟨⟨fun a ha => ?_, fun v hv => ?_⟩, ?_⟩
      · rw [Function.update_of_ne (fun e' => ha (Or.inr ⟨by omega, by omega⟩))]; exact hF a ha
      · by_cases hvu : v = u
        · subst hvu; rw [Function.update_self]; simp only [Ex.eval]
          rw [if_pos]; apply Finset.mem_union_right; apply Finset.mem_image.mpr
          exact ⟨s, Finset.mem_range.mpr (by omega), rfl⟩
        · rw [Function.update_of_ne (by omega), hAF v hv]
          congr 1; apply propext
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro (h' | ⟨s', hs', e'⟩)
            · exact Or.inl h'
            · exact Or.inr ⟨s', by omega, e'⟩
          · rintro (h' | ⟨s', hs', e'⟩)
            · exact Or.inl h'
            · by_cases hss : s' = s
              · subst hss; exact absurd e'.symm (by rw [← hud]; exact Ne.symm hvu ∘ Eq.symm)
              · exact Or.inr ⟨s', by omega, e'⟩
      · rw [Function.update_of_ne (by omega), h187])
  refine hloop.mono (fun _ h => h) (fun σ ⟨⟨hF, hAF⟩, _⟩ => ⟨hF, by unfold leafSet; exact hAF⟩) le_rfl

theorem pick_ht2 (σ0 : ℕ → ℤ) (h : CW I Wl W σ0) (A : Finset ℕ) (hA : AFS I A σ0) (r m : ℕ) (hm : 1 ≤ m)
    (hlen : Wl.length = m * (r + 1)) (h48 : σ0 48 = m) (h55 : σ0 55 = r) (h57 : σ0 57 = r + 1)
    (hBW : I.n + 2 < W) (f : (ℕ → ℤ) → ℝ) (hf : Inv16 f)
    (hfS : ∀ σ σ', (∀ a, ¬ (184 ≤ a ∧ a ≤ 187) → σ a = σ' a) → f σ = f σ') :
    PSHT W PICK (· = σ0)
      (fun σ => ∃ j, j < m ∧ Fr (fun a => (184 ≤ a ∧ a ≤ 187) ∨ XAF I a) σ0 σ ∧ AFS I (A ∪ leafSet Wl r j) σ) f
      (fun _ => (∑ y ∈ Finset.range (2 ^ I.n), f (markSt I (A ∪ leafSet Wl r (y % m)) σ0)) / 2 ^ I.n)
      (I.n + 0) (CPICK I.n r) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by omega
  have hn := n_lt_zL I
  have := zArr_lt I 0 (by norm_num); have hzs : zS I = zL I + 2 := rfl
  have hml : m ≤ I.n := by
    have := h.len_le; rw [hlen] at this; nlinarith
  let f' : (ℕ → ℤ) → ℝ := fun σ => f (markSt I (A ∪ leafSet Wl r ((σ 184).toNat % m)) σ0)
  have hf' : Inv16 f' := fun r r' hA => by simp only [f']; rw [hA 184 (by norm_num)]
  have hf'S : ∀ σ σ', σ 184 = σ' 184 → f' σ = f' σ' := fun σ σ' h => by simp only [f']; rw [h]
  have hX : ∀ a, (184 ≤ a ∧ a ≤ 186) → ¬ CWa I a := fun a ha => reg_not_CWa I a (by omega) (by omega) (by omega)
  have s3 : PSHT W (.st (.seq (.asg 184 (.mod (.v 184) (.v 48))) MARK))
      (fun σ => ∃ σ1, σ1 = σ0 ∧ (∀ a, a ≠ 184 → a ≠ 185 → a ≠ 186 → σ a = σ1 a) ∧
        0 ≤ σ 184 ∧ σ 184 < 2 ^ I.n)
      (fun σ => ∃ j, j < m ∧ Fr (fun a => (184 ≤ a ∧ a ≤ 187) ∨ XAF I a) σ0 σ ∧ AFS I (A ∪ leafSet Wl r j) σ)
      f f' 0 (((Ex.mod (.v 184) (.v 48)).size + 1) + forCost r 1 TMARK) := by
    apply PSHT.st _ hf hf'
    rintro σ ⟨σ1, rfl, hfr, hx0, hx1⟩
    have hF : Fr (fun a => 184 ≤ a ∧ a ≤ 186) σ1 σ := fun a ha => by
      apply hfr <;> intro e <;> exact ha (by omega)
    have hC : CW I Wl W σ := h.fr hF hX
    have c48 : σ 48 = m := by rw [hF 48 (by omega), h48]
    set j := (σ 184).toNat % m with hjd
    have hjm : j < m := Nat.mod_lt _ (by omega)
    have e1 : SHT W (.asg 184 (.mod (.v 184) (.v 48))) (· = σ) (· = Function.update σ 184 (j : ℤ)) 4 := by
      apply SHT.asg (by simp [Ex.depth]); intro σ' e; rw [e]
      have hp : (2 : ℤ) ^ I.n ≤ ((2 ^ W : ℕ) : ℤ) := by
        push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
      refine ⟨by norm_num, ⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩
      · simp only [Ex.eval, c48]
        have := Int.emod_nonneg (σ 184) (show (m : ℤ) ≠ 0 by omega)
        have := Int.emod_lt_of_pos (σ 184) (show (0 : ℤ) < m by omega)
        omega
      · simp only [Ex.eval, c48, hjd]
        congr 1
        rw [Int.natCast_mod, Int.toNat_of_nonneg hx0]
    set σ2 := Function.update σ 184 (j : ℤ) with hσ2
    have hF2 : Fr (fun a => 184 ≤ a ∧ a ≤ 186) σ1 σ2 := fun a ha => by
      rw [hσ2, Function.update_of_ne (fun e => ha (by omega))]; exact hF a ha
    have hC2 : CW I Wl W σ2 := h.fr hF2 hX
    have hA2 : AFS I A σ2 := fun u hu => by
      have := zArr_ge I 8
      rw [hF2 _ (fun h' => by omega)]; exact hA u hu
    have hjl : (j + 1) * (r + 1) ≤ Wl.length := by rw [hlen]; exact Nat.mul_le_mul_right _ hjm
    have e2 := mark_ht σ2 hC2 A hA2 r j hjl (by rw [hσ2, Function.update_self])
      (by rw [hF2 55 (by omega), h55]) (by rw [hF2 57 (by omega), h57])
    refine (SHT.seq e1 (SHT.of_forall'' (fun σ' e => by rw [e]; exact e2))).mono (fun _ h => h) ?_ le_rfl
    rintro σ' ⟨h1, h2⟩
    have hFt : Fr (fun a => (184 ≤ a ∧ a ≤ 187) ∨ XAF I a) σ1 σ' := fun a ha => by
      rw [h1 a (fun h' => ha (by rcases h' with h' | h' <;> [exact Or.inl (by omega); exact Or.inr h'])),
        hF2 a (fun h' => ha (Or.inl (by omega)))]
    refine ⟨⟨j, hjm, hFt, h2⟩, le_of_eq ?_⟩
    simp only [f']; rw [← hjd]
    apply hfS
    intro a ha
    unfold markSt
    by_cases hx : XAF I a
    · rw [if_pos hx]
      have := h2 (a - zArr I 8) (by unfold XAF at hx; omega)
      rw [show zArr I 8 + (a - zArr I 8) = a by unfold XAF at hx; omega] at this
      exact this.symm
    · rw [if_neg hx]; exact (hFt a (fun h' => by rcases h' with h' | h' <;> [exact ha h'; exact hx h'])).symm
  have s2 := samp_ht (W := W) 184 185 186 40 ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ I.n hBW
    (· = σ0) (fun σ e => by rw [e, h.hC.regs.1]) f' hf'
    (fun σ z => hf'S _ _ (by rw [Function.update_of_ne (by norm_num)]))
    (fun σ z => hf'S _ _ (by rw [Function.update_of_ne (by norm_num)]))
  refine (PSHT.seq s2 s3).mono (fun _ h => h) (fun _ h => h) hf hf (fun _ _ _ => by
      simp only [avgP, f', Function.update_self, Function.update_idem]) (Inv16.const _)
    (fun _ _ => le_rfl) (fun σ e => le_of_eq ?_) le_rfl (by simp [CPICK])
  subst e
  rw [avgP_upd0]
  simp [f']

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def PICKS : PS := PS.forL 188 (.v 49) PICK

noncomputable def AofS (I : ListInstance) (σ : ℕ → ℤ) : Finset ℕ :=
  (Finset.range I.n).filter (fun u => σ (zArr I 8 + u) = 1)

theorem AofS_eq (I : ListInstance) (A : Finset ℕ) (σ : ℕ → ℤ) (h : AFS I A σ) (hA : A ⊆ Finset.range I.n) :
    AofS I σ = A := by
  ext u; simp only [AofS, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hu, h1⟩; rw [h u hu] at h1; by_contra hc; rw [if_neg hc] at h1; exact absurd h1 (by norm_num)
  · intro hu; have := Finset.mem_range.mp (hA hu); exact ⟨this, by rw [h u this, if_pos hu]⟩

theorem markSt_AFS (I : ListInstance) (A : Finset ℕ) (σ : ℕ → ℤ) : AFS I A (markSt I A σ) := by
  intro u hu; unfold markSt XAF; rw [if_pos ⟨by omega, by omega⟩]; congr 2; omega

theorem leafSet_card (Wl : List ℕ) (r m j : ℕ) (hnd : Wl.Nodup) (hlen : Wl.length = m * (r + 1)) (hj : j < m) :
    (leafSet Wl r j).card = r := by
  unfold leafSet
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro s hs s' hs' e
  have hs1 := Finset.mem_range.mp hs; have hs2 := Finset.mem_range.mp hs'
  have hjl : (j + 1) * (r + 1) ≤ Wl.length := by rw [hlen]; exact Nat.mul_le_mul_right _ hj
  have i1 : j * (r + 1) + 1 + s < Wl.length := by nlinarith
  have i2 : j * (r + 1) + 1 + s' < Wl.length := by nlinarith
  simp only at e
  rw [List.getD_eq_getElem _ _ i1, List.getD_eq_getElem _ _ i2] at e
  have := (List.Nodup.getElem_inj_iff hnd).mp e
  omega

theorem leafSet_disj (Wl : List ℕ) (r m j j' : ℕ) (hnd : Wl.Nodup) (hlen : Wl.length = m * (r + 1))
    (hj : j < m) (hj' : j' < m) (hne : j ≠ j') : Disjoint (leafSet Wl r j) (leafSet Wl r j') := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨s', hs', e⟩ := Finset.mem_image.mp hu'
  have hs1 := Finset.mem_range.mp hs; have hs2 := Finset.mem_range.mp hs'
  have hjl : (j + 1) * (r + 1) ≤ Wl.length := by rw [hlen]; exact Nat.mul_le_mul_right _ hj
  have hjl' : (j' + 1) * (r + 1) ≤ Wl.length := by rw [hlen]; exact Nat.mul_le_mul_right _ hj'
  have i1 : j * (r + 1) + 1 + s < Wl.length := by nlinarith
  have i2 : j' * (r + 1) + 1 + s' < Wl.length := by nlinarith
  rw [List.getD_eq_getElem _ _ i1, List.getD_eq_getElem _ _ i2] at e
  have h := (List.Nodup.getElem_inj_iff hnd).mp e

  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (j + 1) * (r + 1) ≤ j' * (r + 1) := Nat.mul_le_mul_right _ hl
    nlinarith
  · have : (j' + 1) * (r + 1) ≤ j * (r + 1) := Nat.mul_le_mul_right _ hl
    nlinarith

theorem good_count (Wl : List ℕ) (r m : ℕ) (hnd : Wl.Nodup) (hlen : Wl.length = m * (r + 1))
    (S A : Finset ℕ) (hS : S ⊆ Finset.range m) :
    S.card ≤ (S.filter (fun i => Disjoint (leafSet Wl r i) A)).card + A.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun i => Disjoint (leafSet Wl r i) A)
  set S' := S.filter (fun i => ¬ Disjoint (leafSet Wl r i) A)
  have h2 : S'.card ≤ A.card := by
    have hdisj : (S' : Set ℕ).PairwiseDisjoint (fun i => leafSet Wl r i ∩ A) := by
      intro i hi i' hi' hne
      have hi1 := Finset.mem_range.mp (hS (Finset.mem_filter.mp hi).1)
      have hi2 := Finset.mem_range.mp (hS (Finset.mem_filter.mp hi').1)
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left
          (leafSet_disj Wl r m i i' hnd hlen hi1 hi2 hne))
    have hc := Finset.card_biUnion hdisj
    have hsub : S'.biUnion (fun i => leafSet Wl r i ∩ A) ⊆ A := by
      intro u hu; obtain ⟨_, _, hu'⟩ := Finset.mem_biUnion.mp hu; exact (Finset.mem_inter.mp hu').2
    have hge : S'.card ≤ ∑ i ∈ S', (leafSet Wl r i ∩ A).card := by
      calc S'.card = ∑ i ∈ S', 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          rw [Finset.not_disjoint_iff] at this
          obtain ⟨u, h1, h2⟩ := this
          exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨h1, h2⟩⟩)
    rw [← hc] at hge; exact hge.trans (Finset.card_le_card hsub)
  omega

noncomputable def gPK (I : ListInstance) (U : Finset ℕ) (r ℓ : ℕ) (K q : ℝ) (t : ℕ) (σ : ℕ → ℤ) : ℝ :=
  if σ 44 = 1 then 1 else
    K * q ^ (ℓ - t) * (if AofS I σ ⊆ U ∧ (AofS I σ).card = r * t then 1 else 0)

theorem gPK_inv (I : ListInstance) (U : Finset ℕ) (r ℓ : ℕ) (K q : ℝ) (t : ℕ) : Inv16 (gPK I U r ℓ K q t) := by
  intro σ σ' hA
  have : AofS I σ = AofS I σ' := by
    unfold AofS; congr 1; ext u; rw [hA _ (by have := zArr_ge I 8; omega)]
  simp only [gPK, this, hA 44 (by norm_num)]

theorem gPK_congr (I : ListInstance) (U : Finset ℕ) (r ℓ : ℕ) (K q : ℝ) (t : ℕ) (σ σ' : ℕ → ℤ)
    (h : σ 44 = σ' 44) (hA : AofS I σ = AofS I σ') : gPK I U r ℓ K q t σ = gPK I U r ℓ K q t σ' := by
  simp only [gPK, h, hA]

section
variable {I : ListInstance} {W : ℕ} {Wl : List ℕ}

theorem pick_step (σ1 : ℕ → ℤ) (A : Finset ℕ) (hAF : AFS I A σ1) (hAn : A ⊆ Finset.range I.n)
    (hnd : Wl.Nodup) (hlt : ∀ u ∈ Wl, u < I.n) (r m ℓ t : ℕ) (hm : 1 ≤ m) (hmn : m ≤ I.n)
    (hlen : Wl.length = m * (r + 1)) (ht : t < ℓ)
    (S : Finset ℕ) (hS : S ⊆ Finset.range m) (K q : ℝ) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hSq : 2 * m * q ≤ (S.card : ℝ) - r * ℓ) :
    gPK I (S.biUnion (leafSet Wl r)) r ℓ K q t σ1 ≤
      (∑ y ∈ Finset.range (2 ^ I.n), gPK I (S.biUnion (leafSet Wl r)) r ℓ K q (t + 1)
        (markSt I (A ∪ leafSet Wl r (y % m)) σ1)) / 2 ^ I.n := by
  set U := S.biUnion (leafSet Wl r)
  have hm44 : ∀ j, markSt I (A ∪ leafSet Wl r j) σ1 44 = σ1 44 := fun j => by
    unfold markSt XAF; rw [if_neg (by have := zArr_ge I 8; omega)]
  have hAo : ∀ j, j < m → AofS I (markSt I (A ∪ leafSet Wl r j) σ1) = A ∪ leafSet Wl r j := fun j hj =>
    AofS_eq I _ _ (markSt_AFS I _ σ1) (Finset.union_subset hAn
      (leafSet_sub Wl r j I.n hlt (by rw [hlen]; exact Nat.mul_le_mul_right _ hj)))
  have hA0 : AofS I σ1 = A := AofS_eq I A σ1 hAF hAn
  have hpos : (0 : ℝ) < 2 ^ I.n := by positivity
  by_cases h44 : σ1 44 = 1
  · simp only [gPK, h44, hm44, if_true]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast
    rw [div_self (ne_of_gt hpos)]
  have hnn : ∀ y, 0 ≤ gPK I U r ℓ K q (t + 1) (markSt I (A ∪ leafSet Wl r (y % m)) σ1) := fun y => by
    simp only [gPK]; split_ifs <;> positivity
  by_cases hgood : A ⊆ U ∧ A.card = r * t
  swap
  · simp only [gPK, h44, if_false, hA0, if_neg hgood, mul_zero]
    exact div_nonneg (Finset.sum_nonneg (fun y _ => hnn y)) hpos.le

  let F : ℕ → ℝ := fun j => if j ∈ S ∧ Disjoint (leafSet Wl r j) A then K * q ^ (ℓ - (t + 1)) else 0
  have hF0 : ∀ j, 0 ≤ F j := fun j => by simp only [F]; split_ifs <;> positivity
  have hFle : ∀ y, F (y % m) ≤ gPK I U r ℓ K q (t + 1) (markSt I (A ∪ leafSet Wl r (y % m)) σ1) := by
    intro y
    have hj : y % m < m := Nat.mod_lt _ (by omega)
    simp only [F]
    split_ifs with hc
    · have hcard : (A ∪ leafSet Wl r (y % m)).card = r * (t + 1) := by
        rw [Finset.card_union_of_disjoint (disjoint_comm.mp hc.2), hgood.2,
          leafSet_card Wl r m _ hnd hlen hj]; ring
      simp only [gPK, hm44, h44, if_false, hAo _ hj]
      rw [if_pos ⟨Finset.union_subset hgood.1 (Finset.subset_biUnion_of_mem (leafSet Wl r) hc.1), hcard⟩]
      simp
    · exact hnn y
  have hmM : m ≤ 2 ^ I.n := hmn.trans (Nat.lt_two_pow_self).le
  have hb := (avg_mod_bounds F hF0 m (2 ^ I.n) hm hmM).1
  push_cast at hb
  have hsum : ∑ j ∈ Finset.range m, F j =
      K * q ^ (ℓ - (t + 1)) * ((S.filter (fun i => Disjoint (leafSet Wl r i) A)).card : ℝ) := by
    simp only [F]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    have : (Finset.range m).filter (fun j => j ∈ S ∧ Disjoint (leafSet Wl r j) A) =
        S.filter (fun i => Disjoint (leafSet Wl r i) A) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨Finset.mem_range.mp (hS h.1), h.1, h.2⟩⟩
    rw [this]
  have hcnt := good_count Wl r m hnd hlen S A hS
  have hcnt' : (S.card : ℝ) - A.card ≤ ((S.filter (fun i => Disjoint (leafSet Wl r i) A)).card : ℝ) := by
    have : ((S.card : ℕ) : ℝ) ≤ ((S.filter (fun i => Disjoint (leafSet Wl r i) A)).card : ℝ) + A.card := by
      exact_mod_cast hcnt
    linarith
  have hAr : (A.card : ℝ) ≤ r * ℓ := by
    rw [hgood.2]; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.le) (by positivity)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key : K * q ^ (ℓ - t) ≤ (∑ j ∈ Finset.range m, F j) / (2 * m) := by
    rw [hsum, le_div_iff₀ (by positivity)]
    have e : ℓ - t = (ℓ - (t + 1)) + 1 := by omega
    rw [e, pow_succ]
    have hKq : 0 ≤ K * q ^ (ℓ - (t + 1)) := by positivity
    have : q * (2 * m) ≤ ((S.filter (fun i => Disjoint (leafSet Wl r i) A)).card : ℝ) := by linarith
    calc K * (q ^ (ℓ - (t + 1)) * q) * (2 * m) = K * q ^ (ℓ - (t + 1)) * (q * (2 * m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hKq
  have hlhs : gPK I U r ℓ K q t σ1 = K * q ^ (ℓ - t) := by
    simp only [gPK, h44, if_false, hA0, if_pos hgood, mul_one]
  rw [hlhs]
  refine le_trans key (le_trans hb ?_)
  apply div_le_div_of_nonneg_right _ hpos.le
  exact Finset.sum_le_sum (fun y _ => hFle y)

theorem picks_ht (σ0 : ℕ → ℤ) (h : CW I Wl W σ0) (hA : AFS I ∅ σ0) (r m ℓ : ℕ) (hm : 1 ≤ m)
    (hlen : Wl.length = m * (r + 1)) (h48 : σ0 48 = m) (h49 : σ0 49 = ℓ) (h55 : σ0 55 = r)
    (h57 : σ0 57 = r + 1) (hBW : I.n + 2 < W) (hℓW : ℓ + 2 < 2 ^ W)
    (S : Finset ℕ) (hS : S ⊆ Finset.range m) (K q : ℝ) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hSq : 2 * m * q ≤ (S.card : ℝ) - r * ℓ) :
    PSHT W PICKS (· = σ0)
      (fun σ => (∃ A, AFS I A σ ∧ A ⊆ Finset.range I.n ∧
        Fr (fun a => (184 ≤ a ∧ a ≤ 188) ∨ XAF I a) σ0 σ) ∧ σ 188 = ℓ)
      (gPK I (S.biUnion (leafSet Wl r)) r ℓ K q ℓ) (gPK I (S.biUnion (leafSet Wl r)) r ℓ K q 0)
      (ℓ * (I.n + 0)) (forCost ℓ 1 (CPICK I.n r)) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hml : m ≤ I.n := by
    have := h.len_le; rw [hlen] at this; nlinarith
  set U := S.biUnion (leafSet Wl r)
  let X : ℕ → Prop := fun a => (184 ≤ a ∧ a ≤ 188) ∨ XAF I a
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun _ σ => ∃ A, AFS I A σ ∧ A ⊆ Finset.range I.n ∧ Fr X σ0 σ
  have hX : ∀ a, X a → ¬ CWa I a := fun a ha => by
    rcases ha with ha | ha
    · exact reg_not_CWa I a (by omega) (by omega) (by omega)
    · exact xaf_not_CWa I a ha
  have hXr : ∀ a, (a = 48 ∨ a = 49 ∨ a = 55 ∨ a = 57 ∨ a = 44 ∨ a = 40) → ¬ X a := fun a ha hx => by
    have := zArr_ge I 8
    rcases hx with hx | hx
    · omega
    · unfold XAF at hx; omega
  refine PSHT.forL (W := W) ℓ Inv (gPK I U r ℓ K q) (by norm_num) (by simp [Ex.depth]) hℓW
    (fun σ e => by
      subst e
      exact ⟨∅, fun u hu => by rw [Function.update_of_ne (by have := zArr_ge I 8; omega)]; exact hA u hu,
        Finset.empty_subset _, fun a ha => Function.update_of_ne (fun e => ha (Or.inl (by omega))) _ _⟩)
    (fun j σ _ ⟨A, _, _, hF⟩ => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hF 49 (hXr 49 (by simp)), h49]⟩)
    (fun j σ z ⟨A, hAF, hAn, hF⟩ => ⟨A, fun u hu => by
        rw [Function.update_of_ne (by have := zArr_ge I 8; omega)]; exact hAF u hu, hAn,
      hF.upd 188 z (Or.inl (by omega))⟩)
    (fun j => gPK_inv I U r ℓ K q j)
    (fun j σ z => gPK_congr I U r ℓ K q j _ _ (by rw [Function.update_of_ne (by norm_num)])
      (by unfold AofS; congr 1; ext u; rw [Function.update_of_ne (by have := zArr_ge I 8; omega)]))
    (fun t ht => by
      apply PSHT.of_forall3
      rintro σ1 ⟨⟨A, hAF, hAn, hF⟩, h188⟩
      have hC : CW I Wl W σ1 := h.fr hF hX
      have hp := pick_ht2 σ1 hC A hAF r m hm hlen (by rw [hF 48 (hXr 48 (by simp)), h48])
        (by rw [hF 55 (hXr 55 (by simp)), h55]) (by rw [hF 57 (hXr 57 (by simp)), h57]) hBW
        (gPK I U r ℓ K q (t + 1)) (gPK_inv I U r ℓ K q (t + 1))
        (fun σ σ' hs => gPK_congr I U r ℓ K q (t + 1) σ σ' (hs 44 (by omega))
          (by unfold AofS; congr 1; ext u; rw [hs _ (by have := zArr_ge I 8; omega)]))
      refine hp.mono (fun _ h => h) ?_ (gPK_inv I U r ℓ K q (t + 1)) (gPK_inv I U r ℓ K q (t + 1))
        (Inv16.const _) (gPK_inv I U r ℓ K q t) (fun _ _ => le_rfl) ?_ le_rfl le_rfl
      · rintro σ ⟨j, hj, hF2, hAF2⟩
        have hjl : (j + 1) * (r + 1) ≤ Wl.length := by rw [hlen]; exact Nat.mul_le_mul_right _ hj
        refine ⟨⟨A ∪ leafSet Wl r j, hAF2, Finset.union_subset hAn (leafSet_sub Wl r j I.n h.hlt hjl),
          fun a ha => ?_⟩, ?_⟩
        · rw [hF2 a (fun h' => ha (by rcases h' with h' | h' <;> [exact Or.inl (by omega); exact Or.inr h']))]
          exact hF a ha
        · rw [hF2 188 (fun h' => by rcases h' with h' | h' <;> [omega; (unfold XAF at h'; have := zArr_ge I 8; omega)])]
          exact h188
      · intro σ e; rw [e]
        exact pick_step σ1 A hAF hAn h.hnd h.hlt r m ℓ t hm hml hlen ht S hS K q hK hq hSq)
    |>.mono (fun _ h => h) (fun σ ⟨⟨A, h1, h2, h3⟩, h4⟩ => ⟨⟨A, h1, h2, h3⟩, h4⟩) (gPK_inv I U r ℓ K q ℓ)
      (gPK_inv I U r ℓ K q ℓ) (gPK_inv I U r ℓ K q 0) (gPK_inv I U r ℓ K q 0) (fun _ _ => le_rfl)
      (fun _ _ => le_rfl) le_rfl le_rfl

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def kpA (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop) (e : ℕ) : Prop := ¬ (own I e ∈ A ∧ R (rk I (val I e)))

noncomputable def JQ (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop) : ListQInstance :=
  ⟨gY I (fun _ => False) (kpA I A R), QF (DC I) R⟩

theorem encListQ_JQ (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop) :
    encListQ (JQ I A R) = yG I (fun _ => False) (kpA I A R) ++ encFinset (QF (DC I) R) := rfl

theorem LN_lt (I : ListInstance) (v : Fin I.n) : LN I v = I.L v := by simp [LN, v.isLt]

theorem mem_JQ_L (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop) (v : Fin I.n) (c : ℕ)
    (hc : c ∈ (JQ I A R).I.L v) : ∃ c', c' ∈ I.L v ∧ c = rk I c' ∧ ¬ (v.val ∈ A ∧ R c) := by
  simp only [JQ, gY, gI, Finset.mem_filter] at hc
  obtain ⟨_, t, ht, hct, hkp⟩ := hc
  rw [szN_renI] at ht
  rw [colN_renI I v t ht] at hct
  rw [eN_renI] at hkp
  obtain ⟨h1, h2⟩ := ents_at I v t v.2 ht
  refine ⟨colN I v t, ?_, hct.symm, ?_⟩
  · rw [← LN_lt]; exact colN_mem' I v t ht
  · unfold kpA at hkp; rw [h1, h2] at hkp; rw [← hct]; exact hkp

theorem JQ_colorable (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop) (w : Fin I.n → ℕ)
    (hw : IsListColoring I w) (hA : ∀ v : Fin I.n, v.val ∈ A → ¬ R (rk I (w v))) :
    ListColorable (JQ I A R).I := by
  show ListColorable (gY I (fun _ => False) (kpA I A R))
  rw [colorable_gY_iff]
  refine ⟨fun v => rk I (w v), fun v => ⟨?_, ?_⟩, fun u v hadj _ => ?_⟩
  · rw [L_renI]; exact Finset.mem_image_of_mem _ (hw.1 v)
  · have hwv : w v ∈ LN I v := by rw [LN_lt]; exact hw.1 v
    obtain ⟨t, ht, hct⟩ := colN_surj' I v (w v) hwv
    refine ⟨t, by rw [szN_renI]; exact ht, by rw [colN_renI I v t ht, hct], ?_⟩
    rw [eN_renI]
    obtain ⟨h1, h2⟩ := ents_at I v t v.2 ht
    unfold kpA; rw [h1, h2, hct]
    exact fun h => hA v h.1 h.2
  · intro e
    exact hw.2 u v hadj (rk_inj I _ _ (L_sub_colSet I u _ (hw.1 u)) (L_sub_colSet I v _ (hw.1 v)) e)

theorem colorable_of_JQ (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop)
    (h : ListColorable (JQ I A R).I) : ListColorable I := by
  have h' : ListColorable (gY I (fun _ => False) (kpA I A R)) := h
  rw [colorable_gY_iff] at h'
  obtain ⟨c, h1, h2⟩ := h'
  exact (colorable_renI I).mp ⟨c, fun v => (h1 v).1, fun u v hadj => h2 u v hadj (Iff.rfl)⟩

theorem supQ_ge (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop) (hA : A ⊆ Finset.range I.n) :
    A.card ≤ (JQ I A R).supportedQ.card := by
  unfold ListQInstance.supportedQ
  have key := card_fin_filter (I := (JQ I A R).I) (fun v => (JQ I A R).I.L v ⊆ (JQ I A R).Q)
  refine le_trans (Finset.card_le_card ?_) (le_of_eq (by rw [key]; congr 1; ext v; simp only [Finset.mem_filter]))
  intro v hv
  have hvn : v < I.n := Finset.mem_range.mp (hA hv)
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨hvn, hvn, fun c hc => ?_⟩
  obtain ⟨c', hc', rfl, hnot⟩ := mem_JQ_L I A R ⟨v, hvn⟩ c hc
  simp only [JQ, QF, Finset.mem_filter, Finset.mem_range]
  exact ⟨rk_lt_DC I _ (L_sub_colSet I _ _ hc'), fun hR => hnot ⟨hv, hR⟩⟩

theorem supR_ge (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop) :
    rkF (fun u => ∀ c ∈ LN I u, R (rk I c)) I.n ≤ (JQ I A R).supportedR.card := by
  unfold ListQInstance.supportedR rkF
  have key := card_fin_filter (I := (JQ I A R).I) (fun v => Disjoint ((JQ I A R).I.L v) (JQ I A R).Q)
  refine le_trans (Finset.card_le_card ?_) (le_of_eq (by rw [key]; congr 1; ext v; simp only [Finset.mem_filter]))
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
  refine ⟨hv.1, hv.1, ?_⟩
  rw [Finset.disjoint_left]
  intro c hc hcQ
  obtain ⟨c', hc', rfl, _⟩ := mem_JQ_L I A R ⟨v, hv.1⟩ c hc
  have := hv.2 c' (by rw [LN_lt I ⟨v, hv.1⟩]; exact hc')
  simp only [JQ, QF, Finset.mem_filter] at hcQ
  exact hcQ.2 this

def TBS : St := .seq KEPS (.seq GENC QENC)
def CALLTB (P : Program) : PS := .seq (.st TBS) (.seq (.call P) (.st CPOST))

def XTB (I : ListInstance) (cur a : ℕ) : Prop :=
  (180 ≤ a ∧ a ≤ 181) ∨ Slot I 11 a ∨ (130 ≤ a ∧ a ≤ 139) ∨ (192 ≤ a ∧ a ≤ 194) ∨ a = 20 ∨ cur ≤ a

noncomputable def CTBS (I : ListInstance) : ℕ := CKEPS (NE I) + (CGENC I.n (zL I) + CQENC (DC I))

theorem small_not_XTB (I : ListInstance) (cur a : ℕ) (ha : a < 130) (h20 : a ≠ 20) (hc : 400 ≤ cur) :
    ¬ XTB I cur a := by
  have := zArr_ge I 11; unfold XTB Slot; omega

theorem len_encListQ_JQ (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop) :
    (encListQ (JQ I A R)).length ≤ 2 * zL I := by
  rw [encListQ_JQ, List.length_append, length_encFinset]
  have h1 := len_yG (I := I) (ef := fun _ => False) (kp := kpA I A R)
  have h2 : (QF (DC I) R).card ≤ DC I := (Finset.card_filter_le _ _).trans (by simp)
  have h3 := DC_le_NE I; have h4 := NE_le_zL I
  omega

section
variable {I : ListInstance} {inW : ℕ → Prop} {W : ℕ} {R : ℕ → Prop}

theorem tbs_ht (σ0 : ℕ → ℤ) (h : PC I inW W R σ0) (A : Finset ℕ) (hA : AFS I A σ0)
    (hEF : ∀ v, v < I.n → σ0 (zArr I 10 + v) = 0) (cur : ℕ) (h43 : σ0 43 = cur) (hd : zN0 I ≤ cur)
    (hfresh : ∀ a, cur ≤ a → σ0 a = 0) (hroom : cur + 3 * zL I + 100 < 2 ^ W) :
    SHT W TBS (· = σ0) (fun σ => Fr (XTB I cur) σ0 σ ∧ BuildPost (encListQ (JQ I A R)) cur σ) (CTBS I) := by
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have hNE := NE_le_zL I
  have g10 := zArr_ge I 10
  have d10 := zArr_disj I 10 11 (by norm_num); have d11 := zArr_disj I 11 12 (by norm_num)
  have l15 := zArr_lt I 15 (by norm_num); have d1215 := zArr_disj I 12 15 (by norm_num)
  have s1 := keps_ht σ0 h (· ∈ A) (by intro u hu; rw [hA u hu]; by_cases hu' : u ∈ A <;> simp [hu'])
  refine SHT.seq s1 ?_
  apply SHT.of_forall''
  rintro σ1 ⟨hf1, hke⟩
  have hGP : GPre I (fun _ => False) (kpA I A R) cur W σ1 := by
    refine ⟨(h.hC.fr hf1 (fun a ha => by
        rcases ha with ha | ha
        · exact reg_not_CPa I a (by omega) (by omega)
        · exact slot_not_CPa I 11 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 ha.2)).hB,
      by rw [hf1 43 (by unfold Slot; omega), h43], hd, fun a ha => ?_, by omega, fun v hv => ?_, fun e he => ?_⟩
    · rw [hf1 a (by unfold Slot; omega)]; exact hfresh a ha
    · rw [hf1 _ (by unfold Slot; omega), hEF v hv]; simp
    · rw [hke e he]; unfold kpA; split_ifs <;> simp_all
  have s2 := genc_ht hGP
  refine SHT.seq s2 ?_
  apply SHT.of_forall''
  rintro σ2 ⟨hf2, hlen, hval⟩
  have F12 : Fr (fun a => (180 ≤ a ∧ a ≤ 181) ∨ Slot I 11 a ∨ (130 ≤ a ∧ a ≤ 139) ∨ cur ≤ a) σ0 σ2 :=
    (hf1.trans hf2).mono (fun a ha => by
      rcases ha with (ha | ha) | (ha | ha)
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr ha)))
  have hQP : QPre I R (yG I (fun _ => False) (kpA I A R)) cur W σ2 := by
    refine ⟨Base.fr I h.hC.hB F12 (fun a ha => fun hb => ?_), by rw [F12 43 (by unfold Slot; omega), h43], hd,
      hlen, hval, len_yG, by omega, fun c hc => ?_⟩
    · rcases ha with ha | ha | ha | ha
      · exact reg_not_CPa I a (by omega) (by omega) (Or.inl hb)
      · exact slot_not_CPa I 11 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 ha.2 (Or.inl hb)
      · exact reg_not_CPa I a (by omega) (by omega) (Or.inl hb)
      · have := zArr_lt I 5 (by norm_num); have := zArr_lt I 0 (by norm_num)
        have := zArr_lt I 1 (by norm_num); have := zArr_lt I 2 (by norm_num)
        have := zArr_lt I 3 (by norm_num); have := zArr_lt I 4 (by norm_num)
        unfold BaseA GBa Slot at hb; omega
    · have := DC_le_NE I
      rw [F12 _ (by unfold Slot; omega)]; exact h.hPAL c hc
  refine (qenc_ht I R _ cur W σ2 hQP).mono (fun _ h => h) (fun σ ⟨hf3, _, hb⟩ => ⟨fun a ha => ?_, hb⟩)
    le_rfl
  rw [hf3 a (fun h' => ha (by
    unfold XQ at h'; unfold XTB
    rcases h' with h' | h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))]
  exact F12 a (fun h' => ha (by
    unfold XTB
    rcases h' with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))

theorem calltb_ht (P : Program) (q : Polynomial ℕ) (By E STEP cur : ℕ) (σ0 : ℕ → ℤ)
    (h : PC I inW W R σ0) (A : Finset ℕ) (hA : AFS I A σ0)
    (hEF : ∀ v, v < I.n → σ0 (zArr I 10 + v) = 0) (h43 : σ0 43 = cur) (h45 : σ0 45 = STEP)
    (hd : zN0 I ≤ cur) (hfresh : ∀ a, cur ≤ a → σ0 a = 0)
    (hR : AllRunsBounded P q (encListQ (JQ I A R)) By) (hqE : q.eval (bitSize (encListQ (JQ I A R))) ≤ E)
    (hST : 2 ^ E + 2 * zL I + CPof P + 1 ≤ STEP) (hroom : 4 * (2 ^ E + cur + CPof P) + 4 < 2 ^ W)
    (hroom2 : cur + STEP + 3 * zL I + 100 < 2 ^ W) :
    PSHT W (CALLTB P) (· = σ0)
      (fun σ => (∀ a, 16 ≤ a → ¬ (XTB I cur a ∨ a = 43 ∨ a = 44) → σ a = σ0 a) ∧
        σ 43 = (cur + STEP : ℕ) ∧ (∀ a, cur + STEP ≤ a → σ a = 0) ∧
        ∃ d : Fin By → Bool,
          σ 44 = if outputAfter P noOracle (extendCoins d) (encListQ (JQ I A R)) By = [1] then 1 else σ0 44)
      f44 (fun _ => gEX P (encListQ (JQ I A R)) By (σ0 44)) (0 + By) (CTBS I + CCALL P By) := by
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hly := len_encListQ_JQ I A R
  let hmid : (ℕ → ℤ) → ℝ := fun σ => gEX P (encListQ (JQ I A R)) By (σ 44)
  have hmidI : Inv16 hmid := Inv16_of' (fun a => a = 44) (fun a h => by omega)
    (fun σ σ' h => by simp only [hmid, h 44 rfl])
  have s1 : PSHT W (.st TBS) (· = σ0)
      (fun σ => Fr (XTB I cur) σ0 σ ∧ BuildPost (encListQ (JQ I A R)) cur σ) hmid (fun _ => hmid σ0) 0 (CTBS I) := by
    apply PSHT.st _ hmidI (Inv16.const _)
    intro σ' e; subst σ'
    refine (tbs_ht σ0 h A hA hEF cur h43 hd hfresh (by omega)).mono (fun _ h => h)
      (fun σ ⟨hf, hb⟩ => ⟨⟨hf, hb⟩, le_of_eq ?_⟩) le_rfl
    simp only [hmid]; rw [hf 44 (small_not_XTB I cur _ (by norm_num) (by norm_num) (by omega))]
  refine PSHT.seq s1 (PSHT.of_forall3 (fun σ1 ⟨hf1, hb1⟩ => ?_))
  have c43 : σ1 43 = cur := by rw [hf1 43 (small_not_XTB I cur _ (by norm_num) (by norm_num) (by omega)), h43]
  have c45 : σ1 45 = STEP := by rw [hf1 45 (small_not_XTB I cur _ (by norm_num) (by norm_num) (by omega)), h45]
  have c44 : σ1 44 = σ0 44 := hf1 44 (small_not_XTB I cur _ (by norm_num) (by norm_num) (by omega))
  have hc := callw P (encListQ (JQ I A R)) By q cur STEP E σ1 hb1 c43 c45 (by omega) hR hqE (by omega) hroom
    (by omega) f44 (fun a => a = 44) (fun a h => by omega)
    (fun σ σ' h => by simp only [f44, h 44 rfl])
    (fun o => if o = [1] ∨ σ1 44 = 1 then 1 else 0) (fun o => by
      have e44 : postS cur STEP σ1 (o = [1]) 44 = if o = [1] then 1 else σ1 44 := by
        simp only [postS]; rw [Function.update_of_ne (by norm_num), Function.update_self]; congr
      simp only [f44, e44]
      by_cases ho : o = [1]
      · simp [ho]
      · simp [ho])
  refine hc.mono (fun _ h => h) (fun σ ⟨hfr, h43', _, hz', d, hd'⟩ => ⟨fun a ha hX => ?_, h43', hz', d, ?_⟩)
    f44_inv f44_inv (Inv16.const _) hmidI (fun _ _ => le_rfl) (fun σ e => by
      subst e; simp only [hmid, gEX, c44]; exact le_rfl) le_rfl le_rfl
  · have hlt : a < cur := by
      by_contra hc'; exact hX (Or.inl (by unfold XTB; right; right; right; right; right; omega))
    rw [hfr a ha hlt (fun e => hX (Or.inr (Or.inl e))) (fun e => hX (Or.inr (Or.inr e)))]
    exact hf1 a (fun e => hX (Or.inl e))
  · rw [hd', c44]

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def FIN1 : St := .seq BRP (.seq CNTS (.seq (.asg 53 (.v 141)) (.seq (CONST0 (60 + 8)) (CONST0 (60 + 10)))))

def XF1 (I : ListInstance) (a : ℕ) : Prop :=
  XBR a ∨ Slot I 8 a ∨ XS a ∨ a = 53 ∨ (180 ≤ a ∧ a ≤ 181) ∨ Slot I 10 a

noncomputable def CFIN1 (I : ListInstance) : ℕ :=
  CBRP I.n (NE I) + ((2 + forCost I.n 1 (5 + 4)) + (((Ex.v 141).size + 1) + (CCONST0 I.n + CCONST0 I.n)))

theorem xf1_not_CPa (I : ListInstance) (a : ℕ) (h : XF1 I a) : ¬ CPa I a := by
  rcases h with h | h | h | h | h | h
  · exact reg_not_CPa I a (by unfold XBR at h; omega) (by unfold XBR at h; omega)
  · exact slot_not_CPa I 8 (Or.inr ⟨by norm_num, by norm_num⟩) a h.1 h.2
  · exact reg_not_CPa I a (by unfold XS at h; omega) (by unfold XS at h; omega)
  · subst h; intro h'
    unfold CPa BaseA GBa Slot at h'; have := zArr_ge I 0; have := zArr_ge I 1; have := zArr_ge I 2
    have := zArr_ge I 3; have := zArr_ge I 4; have := zArr_ge I 5; have := zArr_ge I 7; omega
  · exact reg_not_CPa I a (by omega) (by omega)
  · exact slot_not_CPa I 10 (Or.inr ⟨by norm_num, by norm_num⟩) a h.1 h.2

theorem xf1_not_CWa (I : ListInstance) (a : ℕ) (h : XF1 I a) : ¬ CWa I a := by
  rcases h with h | h | h | h | h | h
  · exact reg_not_CWa I a (by unfold XBR at h; omega) (by unfold XBR at h; omega) (by unfold XBR at h; omega)
  · exact slot_not_CWa I 8 (Or.inr (Or.inl rfl)) a h.1 h.2
  · exact reg_not_CWa I a (by unfold XS at h; omega) (by unfold XS at h; omega) (by unfold XS at h; omega)
  · subst h; intro h'
    unfold CWa CPa BaseA GBa Slot at h'; have := zArr_ge I 0; have := zArr_ge I 1; have := zArr_ge I 2
    have := zArr_ge I 3; have := zArr_ge I 4; have := zArr_ge I 5; have := zArr_ge I 7; have := zArr_ge I 9
    have := zArr_ge I 15; omega
  · exact reg_not_CWa I a (by omega) (by omega) (by omega)
  · exact slot_not_CWa I 10 (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)) a h.1 h.2

theorem xf1_not_12 (I : ListInstance) (a : ℕ) (h : XF1 I a) : a < zArr I 12 ∨ zArr I 12 + zS I ≤ a := by
  have := zArr_ge I 12; have := zArr_disj I 8 12 (by norm_num); have := zArr_disj I 10 12 (by norm_num)
  unfold XF1 XBR XS Slot at h; omega

section
variable {I : ListInstance} {inW : ℕ → Prop} {W : ℕ} {R : ℕ → Prop}

theorem fin1_ht (σ0 : ℕ → ℤ) (h : PC I inW W R σ0) (hBW : I.n + 2 < W) :
    SHT W FIN1 (· = σ0) (fun σ => Fr (XF1 I) σ0 σ ∧ AFS I ∅ σ ∧ (∀ v, v < I.n → σ (zArr I 10 + v) = 0) ∧
      σ 53 = rkF (fun u => ∀ c ∈ LN I u, R (rk I c)) I.n) (CFIN1 I) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have hnn := nn_le_zL I
  have g8 := zArr_ge I 8; have l8 := zArr_lt I 8 (by norm_num)
  have g10 := zArr_ge I 10; have d810 := zArr_disj I 8 10 (by norm_num)
  have l15 := zArr_lt I 15 (by norm_num); have d815 := zArr_disj I 8 15 (by norm_num)
  have hreg := h.hC.regs
  have h68 : σ0 68 = zArr I 8 := hreg.2 8 (by norm_num)
  refine SHT.seq (brp_ht σ0 h) (SHT.of_forall'' ?_)
  rintro σ1 ⟨hf1, hb1⟩
  have hSP : SPre (W := W) I.n (zArr I 8) (fun u => ∀ c ∈ LN I u, R (rk I c)) σ1 := by
    refine ⟨?_, ?_, g8, fun u hu => by rw [hb1 u hu]; by_cases hc : ∀ c ∈ LN I u, R (rk I c) <;> simp [hc], by nlinarith, hBW⟩
    · rw [hf1 40 (by unfold XBR Slot; omega)]; exact hreg.1
    · rw [hf1 68 (by unfold XBR Slot; omega)]; exact h68
  refine SHT.seq (cnts_ht _ _ _ _ hSP) (SHT.of_forall'' ?_)
  rintro σ2 ⟨hf2, h141⟩
  refine seqE (asgE 53 (.v 141) σ2 (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])) ?_
  have F3 : Fr (fun a => XBR a ∨ Slot I 8 a ∨ XS a ∨ a = 53) σ0 (Function.update σ2 53 ((Ex.v 141).eval σ2)) :=
    fun a ha => by
      rw [Function.update_of_ne (fun e => ha (Or.inr (Or.inr (Or.inr e)))),
        hf2 a (fun e => ha (Or.inr (Or.inr (Or.inl e)))), hf1 a (fun e => by
          rcases e with e | e
          · exact ha (Or.inl e)
          · exact ha (Or.inr (Or.inl e)))]
  have hCP3 : CP I inW W (Function.update σ2 53 ((Ex.v 141).eval σ2)) :=
    h.hC.fr F3 (fun a ha => xf1_not_CPa I a (by
      rcases ha with ha | ha | ha | ha
      exacts [Or.inl ha, Or.inr (Or.inl ha), Or.inr (Or.inr (Or.inl ha)), Or.inr (Or.inr (Or.inr (Or.inl ha)))]))
  refine SHT.seq (const0_ht _ hCP3 8 (Or.inl rfl)) (SHT.of_forall'' ?_)
  rintro σ4 ⟨hf4, hz4⟩
  have hCP4 : CP I inW W σ4 := hCP3.fr hf4 (fun a ha => by
    rcases ha with ha | ha
    · exact reg_not_CPa I a (by omega) (by omega)
    · exact slot_not_CPa I 8 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 ha.2)
  refine (const0_ht σ4 hCP4 10 (Or.inr rfl)).mono (fun _ h => h) (fun σ ⟨hf5, hz5⟩ => ⟨?_, ?_, hz5, ?_⟩) le_rfl
  · intro a ha
    unfold XF1 at ha
    rw [hf5 a (fun e => ha (e.elim (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
        (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))),
      hf4 a (fun e => ha (e.elim (fun e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
        (fun e => Or.inr (Or.inl e))))]
    exact F3 a (fun e => ha (by
      rcases e with e | e | e | e
      exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr (Or.inl e)), Or.inr (Or.inr (Or.inr (Or.inl e)))]))
  · intro u hu
    rw [hf5 _ (by unfold Slot; omega), hz4 u hu]; simp
  · rw [hf5 53 (by unfold Slot; omega), hf4 53 (by unfold Slot; omega), Function.update_self]
    simp only [Ex.eval]; rw [h141]

theorem cntsA_ht (σ0 : ℕ → ℤ) (h : CP I inW W σ0) (hBW : I.n + 2 < W) (A : Finset ℕ) (hA : AFS I A σ0)
    (hAn : A ⊆ Finset.range I.n) :
    SHT W CNTS (· = σ0) (fun σ => Fr XS σ0 σ ∧ σ 141 = A.card) (2 + forCost I.n 1 (5 + 4)) := by
  have hW := h.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have hnn := nn_le_zL I
  have g8 := zArr_ge I 8
  have l15 := zArr_lt I 15 (by norm_num); have d815 := zArr_disj I 8 15 (by norm_num)
  have hreg := h.regs
  have hSP : SPre (W := W) I.n (zArr I 8) (· ∈ A) σ0 :=
    ⟨hreg.1, hreg.2 8 (by norm_num), g8, fun u hu => by rw [hA u hu]; by_cases hu' : u ∈ A <;> simp [hu'], by nlinarith, hBW⟩
  refine (cnts_ht _ _ _ _ hSP).mono (fun _ h => h) (fun σ ⟨hf, h141⟩ => ⟨hf, ?_⟩) le_rfl
  rw [h141]; unfold rkF
  congr 2
  ext u; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hAn h), h⟩⟩

def FPost (I : ListInstance) (cur STEP : ℕ) (σ0 σ : ℕ → ℤ) : Prop :=
  (∀ a, 16 ≤ a → ¬ (XTB I cur a ∨ a = 43 ∨ a = 44 ∨ XS a) → σ a = σ0 a) ∧
  (∃ c' : ℕ, σ 43 = c' ∧ cur ≤ c' ∧ c' ≤ cur + STEP ∧ ∀ a, c' ≤ a → σ a = 0) ∧
  (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I))

def FIN3 (P : Program) : PS :=
  .seq (.st CNTS) (.ite (.v 54) (.v 141) (.ite (.v 54) (.v 53) (CALLTB P) (.st .skip)) (.st .skip))

noncomputable def CFIN3 (I : ListInstance) (P : Program) (Bt : ℕ) : ℕ :=
  (2 + forCost I.n 1 (5 + 4)) + ((Ex.v 54).size + (Ex.v 141).size +
    (((Ex.v 54).size + (Ex.v 53).size + ((CTBS I + CCALL P Bt) + 0 + 2)) + 0 + 2))

theorem CCALL_mono (P : Program) {B B' : ℕ} (h : B ≤ B') : CCALL P B ≤ CCALL P B' := by
  unfold CCALL; have := Nat.mul_le_mul_left (3 * P.length + 40) (Nat.add_le_add_right h 1); omega

theorem fin3_ht (P : Program) (p q : Polynomial ℕ) (TT : ListQInstance → ℝ)
    (hTB : RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I) TT
      (expErr 1) zeroErr)
    (Bt E STEP cur rl : ℕ) (σ2 : ℕ → ℤ) (h : PC I inW W R σ2) (A : Finset ℕ) (hA : AFS I A σ2)
    (hAn : A ⊆ Finset.range I.n) (hEF : ∀ v, v < I.n → σ2 (zArr I 10 + v) = 0) (h43 : σ2 43 = cur)
    (h45 : σ2 45 = STEP) (hd : zN0 I ≤ cur) (hfresh : ∀ a, cur ≤ a → σ2 a = 0) (h54 : σ2 54 = rl)
    (hBt : rl ≤ A.card → (rl : ℤ) ≤ σ2 53 → budget p (encListQ (JQ I A R)) (TT (JQ I A R)) ≤ Bt)
    (hqE : q.eval (bitSize (encListQ (JQ I A R))) ≤ E)
    (hST : 2 ^ E + 2 * zL I + CPof P + 1 ≤ STEP) (hroom : 4 * (2 ^ E + cur + CPof P) + 4 < 2 ^ W)
    (hroom2 : cur + STEP + 3 * zL I + 100 < 2 ^ W) (hBW : I.n + 2 < W) :
    PSHT W (FIN3 P) (· = σ2) (FPost I cur STEP σ2) f44
      (fun _ => if σ2 44 = 1 then 1 else
        if rl ≤ A.card ∧ (rl : ℤ) ≤ σ2 53 ∧ ListColorable (JQ I A R).I then 1 - expErr 1 I.n else 0)
      (0 + Bt) (CFIN3 I P Bt) := by
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  set V : ℝ := if σ2 44 = 1 then 1 else
    if rl ≤ A.card ∧ (rl : ℤ) ≤ σ2 53 ∧ ListColorable (JQ I A R).I then 1 - expErr 1 I.n else 0 with hVd
  have hV1 : 0 ≤ 1 - expErr 1 I.n := by
    unfold expErr; have : Real.exp (-(1 * (I.n : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ I.n := by positivity
      linarith)
    linarith

  have hskip : ∀ σ3 : ℕ → ℤ, Fr XS σ2 σ3 → (σ2 44 ≠ 1 → V ≤ 0) →
      PSHT W (.st .skip) (· = σ3) (FPost I cur STEP σ2) f44 (fun _ => V) Bt 0 := by
    intro σ3 hf3 hV0
    refine (PSHT.st (P := (· = σ3)) (Q := FPost I cur STEP σ2) (f := f44) (g := fun _ => V) (T := 0)
      (fun σ' e => ?_) f44_inv (Inv16.const _)).mono (fun _ h => h) (fun _ h => h) f44_inv f44_inv
      (Inv16.const _) (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (Nat.zero_le _) le_rfl
    subst σ'
    refine (SHT.skip _).mono (fun _ h => h) (fun σ e => ?_) le_rfl
    subst e
    have e44 : σ 44 = σ2 44 := hf3 44 (by unfold XS; omega)
    refine ⟨⟨fun a _ hX => hf3 a (fun e => hX (Or.inr (Or.inr (Or.inr e)))),
      ⟨cur, by rw [hf3 43 (by unfold XS; omega), h43], le_rfl, by omega,
        fun a ha => by rw [hf3 a (by unfold XS; omega), hfresh a ha]⟩, Or.inl e44⟩, ?_⟩
    unfold f44; rw [e44]
    by_cases hb : σ2 44 = 1
    · rw [if_pos hb]; simp only [hVd, if_pos hb]; exact le_rfl
    · rw [if_neg hb]; exact hV0 hb
  refine PSHT.seq (PSHT.st (P := (· = σ2)) (Q := fun σ => Fr XS σ2 σ ∧ σ 141 = A.card) (f := fun _ => V)
    (g := fun _ => V) (fun σ' e => ?_) (Inv16.const _) (Inv16.const _)) (PSHT.of_forall3 ?_)
  · subst σ'
    exact (cntsA_ht σ2 h.hC hBW A hA hAn).mono (fun _ h => h) (fun σ hσ => ⟨hσ, le_rfl⟩) le_rfl
  rintro σ3 ⟨hf3, h141⟩
  have c54 : σ3 54 = rl := by rw [hf3 54 (by unfold XS; omega), h54]
  have c53 : σ3 53 = σ2 53 := hf3 53 (by unfold XS; omega)
  refine PSHT.ite (T1 := (Ex.v 54).size + (Ex.v 53).size + ((CTBS I + CCALL P Bt) + 0 + 2)) (T2 := 0)
    (Inv16.const _) (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => by simp [Ex.ok]) ?_ ?_
  · apply PSHT.of_forall3
    rintro σ' ⟨e, hle⟩; subst σ'
    simp only [Ex.eval, c54, h141] at hle
    have hle' : rl ≤ A.card := by exact_mod_cast hle
    refine PSHT.ite (T1 := CTBS I + CCALL P Bt) (T2 := 0) (Inv16.const _) (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => by simp [Ex.ok]) ?_ ?_
    · apply PSHT.of_forall3
      rintro σ' ⟨e, hle2⟩; subst σ'
      simp only [Ex.eval, c54, c53] at hle2
      have hPC3 : PC I inW W R σ3 := h.fr hf3 (fun a ha => reg_not_CPa I a (by unfold XS at ha; omega)
        (by unfold XS at ha; omega)) (fun a ha => by have := zArr_ge I 12; unfold XS at ha; omega)
      have hA3 : AFS I A σ3 := fun u hu => by rw [hf3 _ (by have := zArr_ge I 8; unfold XS; omega)]; exact hA u hu
      have hEF3 : ∀ v, v < I.n → σ3 (zArr I 10 + v) = 0 := fun v hv => by
        rw [hf3 _ (by have := zArr_ge I 10; unfold XS; omega)]; exact hEF v hv
      have hfr3 : ∀ a, cur ≤ a → σ3 a = 0 := fun a ha => by rw [hf3 a (by unfold XS; omega)]; exact hfresh a ha
      have hJ := hTB (JQ I A R) trivial
      have hc := calltb_ht P q (budget p (encListQ (JQ I A R)) (TT (JQ I A R))) E STEP cur σ3 hPC3 A hA3 hEF3
        (by rw [hf3 43 (by unfold XS; omega), h43]) (by rw [hf3 45 (by unfold XS; omega), h45]) hd hfr3
        hJ.1 hqE hST hroom hroom2
      refine hc.mono (fun _ h => h) (fun σ ⟨hfr, h43', hz', d, hd'⟩ => ⟨fun a ha hX => ?_,
          ⟨cur + STEP, h43', by omega, le_rfl, hz'⟩, ?_⟩) f44_inv f44_inv (Inv16.const _) (Inv16.const _)
        (fun _ _ => le_rfl) (fun σ e => ?_) (by omega) (by have := CCALL_mono P (hBt hle' hle2); omega)
      · rw [hfr a ha (fun e => hX (by
          rcases e with e | e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr (Or.inl e))))]
        exact hf3 a (fun e => hX (Or.inr (Or.inr (Or.inr e))))
      · rw [hd']
        split_ifs with ho
        · right; refine ⟨rfl, colorable_of_JQ I A R ?_⟩
          exact rdb_no_one' hTB (JQ I A R) trivial _ le_rfl d ho
        · left; exact hf3 44 (by unfold XS; omega)
      · subst σ
        have e44 : σ3 44 = σ2 44 := hf3 44 (by unfold XS; omega)
        simp only [hVd]
        by_cases hb : σ2 44 = 1
        · rw [if_pos hb, e44, hb, gEX_one]
        · rw [if_neg hb, e44, gEX_eq _ _ _ _ hb]
          split_ifs with hc'
          · exact hJ.2.1 hc'.2.2
          · unfold coinFrac; positivity
    · apply PSHT.of_forall3
      rintro σ' ⟨e, hle2⟩; subst σ'
      simp only [Ex.eval, c54, c53] at hle2
      exact hskip σ3 hf3 (fun hb => by
        simp only [hVd, if_neg hb]; rw [if_neg (fun hc => hle2 hc.2.1)])
  · apply PSHT.of_forall3
    rintro σ' ⟨e, hle⟩; subst σ'
    simp only [Ex.eval, c54, h141] at hle
    exact hskip σ3 hf3 (fun hb => by
      simp only [hVd, if_neg hb]; rw [if_neg (fun hc => hle (by exact_mod_cast hc.1))])

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def centerOf (Wl : List ℕ) (r i : ℕ) : ℕ := Wl.getD (i * (r + 1)) 0

def StarOK (I : ListInstance) (Wl : List ℕ) (r : ℕ) (w : Fin I.n → ℕ) (R : ℕ → Prop) (i : ℕ) : Prop :=
  (∀ c ∈ LN I (centerOf Wl r i), R (rk I c)) ∧ ∀ u ∈ leafSet Wl r i, ¬ R (rk I (wN I w u))

def goodR (I : ListInstance) (Wl : List ℕ) (r m ℓ : ℕ) (q : ℝ) (R : ℕ → Prop) : Prop :=
  ∃ w : Fin I.n → ℕ, IsListColoring I w ∧ ∃ S ⊆ Finset.range m,
    2 * m * q ≤ (S.card : ℝ) - r * ℓ ∧ ∀ i ∈ S, StarOK I Wl r w R i

theorem brc_ge (Wl : List ℕ) (r m n : ℕ) (hnd : Wl.Nodup) (hlen : Wl.length = m * (r + 1))
    (hlt : ∀ u ∈ Wl, u < n) (S : Finset ℕ) (hS : S ⊆ Finset.range m) (pr : ℕ → Prop)
    (hpr : ∀ i ∈ S, pr (centerOf Wl r i)) : S.card ≤ rkF pr n := by
  have hidx : ∀ i ∈ S, i * (r + 1) < Wl.length := fun i hi => by
    have := Finset.mem_range.mp (hS hi)
    rw [hlen]; exact Nat.mul_lt_mul_of_pos_right this (by omega)
  rw [← Finset.card_image_of_injOn (f := centerOf Wl r)]
  · unfold rkF
    apply Finset.card_le_card
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hpr i hi⟩
    unfold centerOf; rw [List.getD_eq_getElem _ _ (hidx i hi)]
    exact hlt _ (List.getElem_mem _)
  · intro i hi j hj e
    simp only [centerOf] at e
    rw [List.getD_eq_getElem _ _ (hidx i hi), List.getD_eq_getElem _ _ (hidx j hj)] at e
    have := (List.Nodup.getElem_inj_iff hnd).mp e
    exact Nat.eq_of_mul_eq_mul_right (by omega) this

def REST (P : Program) : PS := .seq (.st FIN1) (.seq PICKS (FIN3 P))
def FIN (P : Program) : PS := .seq PALS (REST P)

def XFIN (I : ListInstance) (cur a : ℕ) : Prop :=
  XPL a ∨ Slot I 12 a ∨ XF1 I a ∨ (184 ≤ a ∧ a ≤ 188) ∨ XAF I a ∨ XTB I cur a ∨ a = 43 ∨ a = 44 ∨ XS a

def FinPost (I : ListInstance) (cur STEP : ℕ) (σ0 σ : ℕ → ℤ) : Prop :=
  (∀ a, 16 ≤ a → ¬ XFIN I cur a → σ a = σ0 a) ∧
  (∃ c' : ℕ, σ 43 = c' ∧ cur ≤ c' ∧ c' ≤ cur + STEP ∧ ∀ a, c' ≤ a → σ a = 0) ∧
  (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I))

structure FE (I : ListInstance) (W : ℕ) (P : Program) (p q : Polynomial ℕ) (TT : ListQInstance → ℝ)
    (rl Bt E STEP cur : ℕ) : Prop where
  hTB : RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I) TT
      (expErr 1) zeroErr
  hBt : ∀ A R, A ⊆ Finset.range I.n → rl ≤ A.card → rl ≤ rkF (fun u => ∀ c ∈ LN I u, R (rk I c)) I.n →
    budget p (encListQ (JQ I A R)) (TT (JQ I A R)) ≤ Bt
  hqE : ∀ A R, q.eval (bitSize (encListQ (JQ I A R))) ≤ E
  hd : zN0 I ≤ cur
  hST : 2 ^ E + 2 * zL I + CPof P + 1 ≤ STEP
  hroom : 4 * (2 ^ E + cur + CPof P) + 4 < 2 ^ W
  hroom2 : cur + STEP + 3 * zL I + 100 < 2 ^ W
  hBW : I.n + 2 < W
  hDW : 2 * DC I + 2 < W

structure FS (I : ListInstance) (W : ℕ) (Wl : List ℕ) (r m ℓ cur STEP : ℕ) (σ : ℕ → ℤ) : Prop where
  hCW : CW I Wl W σ
  hlen : Wl.length = m * (r + 1)
  hm : 1 ≤ m
  h48 : σ 48 = m
  h49 : σ 49 = ℓ
  h54 : σ 54 = (r * ℓ : ℕ)
  h55 : σ 55 = r
  h57 : σ 57 = r + 1
  h43 : σ 43 = cur
  h45 : σ 45 = STEP
  hfresh : ∀ a, cur ≤ a → σ a = 0
  hℓW : ℓ + 2 < 2 ^ W

noncomputable def CREST (I : ListInstance) (P : Program) (r ℓ Bt : ℕ) : ℕ :=
  CFIN1 I + (forCost ℓ 1 (CPICK I.n r) + CFIN3 I P Bt)

noncomputable def CFIN (I : ListInstance) (P : Program) (r ℓ Bt : ℕ) : ℕ := CPALS (DC I) + CREST I P r ℓ Bt

section
variable {I : ListInstance} {W : ℕ} {Wl : List ℕ}

theorem small_fin (I : ListInstance) (cur a : ℕ) (hc : zN0 I ≤ cur) (h1 : 16 ≤ a) (h2 : a < 130) (h3 : a ≠ 43)
    (h4 : a ≠ 44) (h5 : a ≠ 20) (h6 : a ≠ 53) : ¬ XFIN I cur a := by
  have := zArr_ge I 8; have := zArr_ge I 10; have := zArr_ge I 11; have := zArr_ge I 12
  have := zArr_lt I 15 (by norm_num); have := zArr_ge I 15
  intro h
  unfold XFIN XPL XF1 XBR XS XAF XTB Slot at h; omega

theorem below_fin (I : ListInstance) (cur a : ℕ) (hc : zN0 I ≤ cur) (h : XFIN I cur a) (h43 : a ≠ 43)
    (h44 : a ≠ 44) (h20 : a ≠ 20) (ha : a < cur) : a < zN0 I := by
  have := zArr_ge I 8; have := zArr_ge I 10; have := zArr_ge I 11; have := zArr_ge I 12
  have l15 := zArr_lt I 15 (by norm_num); have := zArr_ge I 15
  have d8 := zArr_disj I 8 15 (by norm_num); have d10 := zArr_disj I 10 15 (by norm_num)
  have d11 := zArr_disj I 11 15 (by norm_num); have d12 := zArr_disj I 12 15 (by norm_num)
  have hn := n_lt_zL I; have hzs : zS I = zL I + 2 := rfl
  unfold XFIN XPL XF1 XBR XS XAF XTB Slot at h; omega

theorem rest_ht (P : Program) (p qp : Polynomial ℕ) (TT : ListQInstance → ℝ) (Bt E STEP cur r m ℓ : ℕ)
    (hF : FE I W P p qp TT (r * ℓ) Bt E STEP cur) (σ1 : ℕ → ℤ) (hS : FS I W Wl r m ℓ cur STEP σ1)
    (R : ℕ → Prop) (hPAL : ∀ c, c < DC I → σ1 (zArr I 12 + c) = if R c then 1 else 0)
    (S : Finset ℕ) (hSm : S ⊆ Finset.range m) (Kc qc : ℝ) (hK0 : 0 ≤ Kc) (hq0 : 0 ≤ qc)
    (hSq : 2 * m * qc ≤ (S.card : ℝ) - r * ℓ)
    (hgood : Kc ≠ 0 → Kc ≤ 1 - expErr 1 I.n ∧ ∃ w, IsListColoring I w ∧ ∀ i ∈ S, StarOK I Wl r w R i) :
    PSHT W (REST P) (· = σ1) (FinPost I cur STEP σ1) f44
      (fun _ => if σ1 44 = 1 then 1 else Kc * qc ^ ℓ) (0 + (ℓ * (I.n + 0) + (0 + Bt))) (CREST I P r ℓ Bt) := by
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hd := hF.hd
  have hW := hS.hCW.hC.hW; unfold WOK at hW
  have hzs : zS I = zL I + 2 := rfl
  have hn := n_lt_zL I
  have g8 := zArr_ge I 8; have d810 := zArr_disj I 8 10 (by norm_num); have d812 := zArr_disj I 8 12 (by norm_num)
  have g12 := zArr_ge I 12; have l15 := zArr_lt I 15 (by norm_num); have d1215 := zArr_disj I 12 15 (by norm_num)
  set U := S.biUnion (leafSet Wl r)
  have hPC : PC I (· ∈ Wl) W R σ1 := ⟨hS.hCW.hC, hPAL⟩
  refine PSHT.seq (PSHT.st (P := (· = σ1))
    (Q := fun σ => Fr (XF1 I) σ1 σ ∧ AFS I ∅ σ ∧ (∀ v, v < I.n → σ (zArr I 10 + v) = 0) ∧
      σ 53 = rkF (fun u => ∀ c ∈ LN I u, R (rk I c)) I.n)
    (f := gPK I U r ℓ Kc qc 0) (g := fun _ => if σ1 44 = 1 then 1 else Kc * qc ^ ℓ) (fun σ' e => ?_)
    (gPK_inv I U r ℓ Kc qc 0) (Inv16.const _)) (PSHT.of_forall3 ?_)
  · subst σ'
    refine (fin1_ht σ1 hPC hF.hBW).mono (fun _ h => h) (fun σ hσ => ⟨hσ, le_of_eq ?_⟩) le_rfl
    obtain ⟨hf, hA0, _, _⟩ := hσ
    have e44 : σ 44 = σ1 44 := hf 44 (by unfold XF1 XBR XS Slot; omega)
    have hA : AofS I σ = ∅ := AofS_eq I ∅ σ hA0 (Finset.empty_subset _)
    simp only [gPK, e44, hA, Finset.empty_subset, Finset.card_empty, mul_zero, true_and, if_true,
      Nat.sub_zero, mul_one]
  rintro σ1' ⟨hf1, hA1, hEF1, h53⟩
  have nX1 : ∀ a, a < 140 → a ≠ 53 → σ1' a = σ1 a := fun a ha h53' =>
    hf1 a (by unfold XF1 XBR XS Slot; omega)
  have hCW1 : CW I Wl W σ1' := hS.hCW.fr hf1 (fun a ha => xf1_not_CWa I a ha)
  have hpk := picks_ht σ1' hCW1 hA1 r m ℓ hS.hm hS.hlen (by rw [nX1 48 (by norm_num) (by norm_num), hS.h48])
    (by rw [nX1 49 (by norm_num) (by norm_num), hS.h49]) (by rw [nX1 55 (by norm_num) (by norm_num), hS.h55])
    (by rw [nX1 57 (by norm_num) (by norm_num), hS.h57]) hF.hBW hS.hℓW S hSm Kc qc hK0 hq0 hSq
  refine PSHT.seq hpk (PSHT.of_forall3 ?_)
  rintro σ2 ⟨⟨A, hA2, hAn, hf2⟩, _⟩
  have F12 := hf1.trans hf2
  have nX2 : ∀ a, a < 140 → a ≠ 53 → σ2 a = σ1 a := fun a ha h53' =>
    F12 a (by unfold XF1 XBR XS XAF Slot; omega)
  have hPC2 : PC I (· ∈ Wl) W R σ2 := hPC.fr F12
    (fun a ha => by
      rcases ha with ha | ha | ha
      · exact xf1_not_CPa I a ha
      · exact reg_not_CPa I a (by omega) (by omega)
      · exact slot_not_CPa I 8 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 (by unfold XAF at ha; omega))
    (fun a ha => by
      rcases ha with ha | ha | ha
      · exact xf1_not_12 I a ha
      · left; omega
      · left; unfold XAF at ha; omega)
  have hEF2 : ∀ v, v < I.n → σ2 (zArr I 10 + v) = 0 := fun v hv => by
    rw [hf2 _ (by unfold XAF; omega)]; exact hEF1 v hv
  have hfr2 : ∀ a, cur ≤ a → σ2 a = 0 := fun a ha => by
    have := zArr_disj I 10 15 (by norm_num); have := zArr_ge I 10
    rw [F12 a (by unfold XF1 XBR XS XAF Slot; omega)]; exact hS.hfresh a ha
  have c53 : σ2 53 = rkF (fun u => ∀ c ∈ LN I u, R (rk I c)) I.n := by
    rw [hf2 53 (by unfold XAF; omega)]; exact h53
  have c44 : σ2 44 = σ1 44 := nX2 44 (by norm_num) (by norm_num)
  have h3 := fin3_ht P p qp TT hF.hTB Bt E STEP cur (r * ℓ) σ2 hPC2 A hA2 hAn hEF2
    (by rw [nX2 43 (by norm_num) (by norm_num), hS.h43]) (by rw [nX2 45 (by norm_num) (by norm_num), hS.h45])
    hd hfr2 (by rw [nX2 54 (by norm_num) (by norm_num), hS.h54]) (fun h1 h2 => hF.hBt A R hAn h1 (by rw [c53] at h2; exact_mod_cast h2)) (hF.hqE A R) hF.hST hF.hroom
    hF.hroom2 hF.hBW
  refine h3.mono (fun _ h => h) (fun σ ⟨hfr, hcur, h44⟩ => ⟨fun a ha hX => ?_, hcur, ?_⟩) f44_inv f44_inv
    (Inv16.const _) (gPK_inv I U r ℓ Kc qc ℓ) (fun _ _ => le_rfl) (fun σ e => ?_) le_rfl le_rfl
  · rw [hfr a ha (fun h' => hX (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))]
    exact F12 a (fun h' => hX (by
      rcases h' with h' | h' | h'
      exacts [Or.inr (Or.inr (Or.inl h')), Or.inr (Or.inr (Or.inr (Or.inl h'))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))]))
  · rw [c44] at h44; exact h44
  · subst σ
    have hA2' : AofS I σ2 = A := AofS_eq I A σ2 hA2 hAn
    simp only [gPK, hA2', c44, Nat.sub_self, pow_zero, mul_one]
    by_cases hb : σ1 44 = 1
    · simp [hb]
    · rw [if_neg hb, if_neg hb]
      by_cases hc : A ⊆ U ∧ A.card = r * ℓ
      · rw [if_pos hc]
        by_cases hK : Kc = 0
        · rw [hK]; split_ifs <;> linarith [show (0:ℝ) ≤ 1 - expErr 1 I.n from by
            unfold expErr; have : Real.exp (-(1 * (I.n : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
              have : (0 : ℝ) ≤ I.n := by positivity
              linarith)
            linarith]
        obtain ⟨hKle, w, hw, hok⟩ := hgood hK
        have hSc : r * ℓ ≤ S.card := by
          have h0 : (0:ℝ) ≤ 2 * m * qc := by positivity
          have : (r : ℝ) * ℓ ≤ S.card := by linarith
          exact_mod_cast this
        have hbr : S.card ≤ rkF (fun u => ∀ c ∈ LN I u, R (rk I c)) I.n :=
          brc_ge Wl r m I.n hS.hCW.hnd hS.hlen hS.hCW.hlt S hSm _ (fun i hi => (hok i hi).1)
        have hcol : ListColorable (JQ I A R).I := by
          apply JQ_colorable I A R w hw
          intro v hv
          obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp (hc.1 hv)
          have := (hok i hi).2 v hvi
          unfold wN at this; rw [dif_pos v.2] at this
          exact this
        rw [if_pos ⟨by omega, by rw [c53]; exact_mod_cast (hSc.trans hbr), hcol⟩]
        rw [mul_one]; exact hKle
      · rw [if_neg hc, mul_zero]
        split_ifs
        · unfold expErr; have : Real.exp (-(1 * (I.n : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
            have : (0 : ℝ) ≤ I.n := by positivity
            linarith)
          linarith
        · exact le_rfl

def palR (D y c : ℕ) : Prop := c < D ∧ dig y c = 3

noncomputable def F1 (I : ListInstance) (Wl : List ℕ) (r m ℓ : ℕ) (K q : ℝ) (σ : ℕ → ℤ) : ℝ :=
  if σ 44 = 1 then 1 else
    if goodR I Wl r m ℓ q (fun c => c < DC I ∧ σ (zArr I 12 + c) = 1) then K * q ^ ℓ else 0

theorem F1_congr (I : ListInstance) (Wl : List ℕ) (r m ℓ : ℕ) (K q : ℝ) (σ σ' : ℕ → ℤ)
    (h : ∀ a, (a = 44 ∨ zArr I 12 ≤ a) → σ a = σ' a) : F1 I Wl r m ℓ K q σ = F1 I Wl r m ℓ K q σ' := by
  have e : (fun c => c < DC I ∧ σ (zArr I 12 + c) = 1) = (fun c => c < DC I ∧ σ' (zArr I 12 + c) = 1) := by
    funext c; rw [h _ (Or.inr (by omega))]
  simp only [F1, e, h 44 (Or.inl rfl)]

theorem F1_inv (I : ListInstance) (Wl : List ℕ) (r m ℓ : ℕ) (K q : ℝ) : Inv16 (F1 I Wl r m ℓ K q) :=
  Inv16_of' (fun a => a = 44 ∨ zArr I 12 ≤ a) (fun a h => by have := zArr_ge I 12; omega)
    (fun σ σ' h => F1_congr I Wl r m ℓ K q σ σ' h)

theorem fin_ht (P : Program) (p qp : Polynomial ℕ) (TT : ListQInstance → ℝ) (Bt E STEP cur r m ℓ : ℕ)
    (hF : FE I W P p qp TT (r * ℓ) Bt E STEP cur) (σ0 : ℕ → ℤ) (hS : FS I W Wl r m ℓ cur STEP σ0)
    (K q : ℝ) (hK0 : 0 ≤ K) (hK1 : K ≤ 1 - expErr 1 I.n) (hq0 : 0 ≤ q) (hrm : r * ℓ ≤ m) :
    PSHT W (FIN P) (· = σ0) (FinPost I cur STEP σ0) f44
      (fun _ => (∑ y ∈ Finset.range (4 ^ DC I), F1 I Wl r m ℓ K q (palSt I σ0 y)) / 4 ^ DC I)
      ((0 + (2 * DC I + 0)) + (0 + (ℓ * (I.n + 0) + (0 + Bt)))) (CFIN I P r ℓ Bt) := by
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hd := hF.hd
  have hzs : zS I = zL I + 2 := rfl
  have hDC := DC_le_NE I; have hNE := NE_le_zL I
  have g12 := zArr_ge I 12; have l15 := zArr_lt I 15 (by norm_num); have d1215 := zArr_disj I 12 15 (by norm_num)
  refine PSHT.seq (pals_ht σ0 hS.hCW.hC.hB hS.hCW.hC.hW hF.hDW (F1 I Wl r m ℓ K q) (F1_inv I Wl r m ℓ K q)
    (fun σ σ' h => F1_congr I Wl r m ℓ K q σ σ' (fun a ha => h a (by unfold XPL; omega))))
    (PSHT.of_forall3 ?_)
  rintro σ1 ⟨y, hy, hσ1⟩
  have F01 : Fr (fun a => XPL a ∨ Slot I 12 a) σ0 σ1 := fun a ha => by
    rw [hσ1 a (fun h => ha (Or.inl h))]; unfold palSt
    rw [if_neg (fun h => ha (Or.inr (by unfold Slot; omega)))]
  have nX : ∀ a, a < 170 → σ1 a = σ0 a := fun a ha => F01 a (by unfold XPL Slot; omega)
  let R : ℕ → Prop := palR (DC I) y
  have hpal1 : ∀ c, c < DC I → σ1 (zArr I 12 + c) = if dig y c = 3 then 1 else 0 := fun c hc => by
    rw [hσ1 _ (by unfold XPL; omega)]; unfold palSt; rw [if_pos ⟨by omega, by omega⟩]
    rw [Nat.add_sub_cancel_left]
  have hPAL : ∀ c, c < DC I → σ1 (zArr I 12 + c) = if R c then 1 else 0 := fun c hc => by
    rw [hpal1 c hc]; by_cases h3 : dig y c = 3 <;> simp [R, palR, hc, h3]
  have hS1 : FS I W Wl r m ℓ cur STEP σ1 :=
    ⟨hS.hCW.fr F01 (fun a ha => by
        rcases ha with ha | ha
        · exact xpl_not_CWa I a ha
        · exact slot12_not_CWa I a ha.1 ha.2),
      hS.hlen, hS.hm, by rw [nX 48 (by norm_num)]; exact hS.h48, by rw [nX 49 (by norm_num)]; exact hS.h49,
      by rw [nX 54 (by norm_num)]; exact hS.h54, by rw [nX 55 (by norm_num)]; exact hS.h55,
      by rw [nX 57 (by norm_num)]; exact hS.h57, by rw [nX 43 (by norm_num)]; exact hS.h43,
      by rw [nX 45 (by norm_num)]; exact hS.h45,
      fun a ha => by rw [F01 a (by unfold XPL Slot; omega)]; exact hS.hfresh a ha, hS.hℓW⟩
  have hRe : (fun c => c < DC I ∧ σ1 (zArr I 12 + c) = 1) = R := by
    funext c; apply propext; simp only [R, palR]
    constructor
    · rintro ⟨hc, h1⟩; rw [hpal1 c hc] at h1; refine ⟨hc, ?_⟩; by_contra hn; rw [if_neg hn] at h1; norm_num at h1
    · rintro ⟨hc, h3⟩; exact ⟨hc, by rw [hpal1 c hc, if_pos h3]⟩
  have c44 : σ1 44 = σ0 44 := nX 44 (by norm_num)
  have hpost : ∀ σ, FinPost I cur STEP σ1 σ → FinPost I cur STEP σ0 σ := fun σ ⟨hfr, hcur, h44⟩ =>
    ⟨fun a ha hX => by
      rw [hfr a ha hX]
      exact F01 a (fun h' => hX (by
        rcases h' with h' | h'
        exacts [Or.inl h', Or.inr (Or.inl h')])), hcur, by rw [← c44]; exact h44⟩
  by_cases hg : goodR I Wl r m ℓ q R
  · have hg' := hg
    obtain ⟨w, hw, S, hSm, hSq, hok⟩ := hg
    refine (rest_ht P p qp TT Bt E STEP cur r m ℓ hF σ1 hS1 R hPAL S hSm K q hK0 hq0 hSq
      (fun _ => ⟨hK1, w, hw, hok⟩)).mono (fun _ h => h) hpost f44_inv f44_inv (Inv16.const _)
      (F1_inv I Wl r m ℓ K q) (fun _ _ => le_rfl) (fun σ e => ?_) le_rfl le_rfl
    subst σ
    unfold F1; rw [hRe, if_pos hg']
  · have hSq : 2 * m * (0 : ℝ) ≤ ((Finset.range m).card : ℝ) - r * ℓ := by
      rw [Finset.card_range]
      have : ((r * ℓ : ℕ) : ℝ) ≤ m := by exact_mod_cast hrm
      push_cast at this; linarith
    refine (rest_ht P p qp TT Bt E STEP cur r m ℓ hF σ1 hS1 R hPAL (Finset.range m) (fun _ h => h) 0 0
      le_rfl le_rfl hSq (fun h => absurd rfl h)).mono (fun _ h => h) hpost f44_inv f44_inv (Inv16.const _)
      (F1_inv I Wl r m ℓ K q) (fun _ _ => le_rfl) (fun σ e => ?_) le_rfl le_rfl
    subst σ
    unfold F1; rw [hRe, if_neg hg]
    split_ifs <;> simp

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

noncomputable def LcOf (I : ListInstance) (Wl : List ℕ) (r i : ℕ) : Finset ℕ := (LN I (centerOf Wl r i)).image (rk I)
noncomputable def TcOf (I : ListInstance) (w : Fin I.n → ℕ) (Wl : List ℕ) (r i : ℕ) : Finset ℕ :=
  ((leafSet Wl r i).filter (· < I.n)).image (fun u => rk I (wN I w u))

theorem wN_mem (I : ListInstance) (w : Fin I.n → ℕ) (hw : IsListColoring I w) (u : ℕ) (hu : u < I.n) :
    wN I w u ∈ colSet I := by
  unfold wN; rw [dif_pos hu]; exact L_sub_colSet I _ _ (hw.1 _)

theorem leaf_mem_take (Wl : List ℕ) (r i u : ℕ) (hi : (i + 1) * (r + 1) ≤ Wl.length) (hu : u ∈ leafSet Wl r i) :
    u ∈ (Wl.drop (i * (r + 1) + 1)).take r := by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
  have hs' := Finset.mem_range.mp hs
  have hidx : i * (r + 1) + 1 + s < Wl.length := by nlinarith
  rw [List.getD_eq_getElem _ _ hidx]
  have hl : s < ((Wl.drop (i * (r + 1) + 1)).take r).length := by
    simp only [List.length_take, List.length_drop]; omega
  have := List.getElem_mem hl
  simp only [List.getElem_take, List.getElem_drop] at this
  exact this

theorem fin_math (I : ListInstance) (k Δ₁ : ℕ) (w : Fin I.n → ℕ) (hw : IsListColoring I w) (hML : MaxListLE k I)
    (Wl : List ℕ) (r m ℓ : ℕ) (hm : 1 ≤ m) (hlen : Wl.length = m * (r + 1)) (hlt : ∀ u ∈ Wl, u < I.n)
    (q : ℝ) (hq : 0 ≤ q) :
    (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * sC I k Δ₁ w r Wl - (2 * m * q + r * ℓ) ≤
      m * ((∑ y ∈ Finset.range (4 ^ DC I),
        (if goodR I Wl r m ℓ q (palR (DC I) y) then (1 : ℝ) else 0)) / 4 ^ DC I) := by
  set D := DC I
  set θ : ℝ := 2 * m * q + r * ℓ
  have hθ : 0 ≤ θ := by positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let ev : ℕ → ℕ → Prop := fun y i =>
    (∀ c ∈ LcOf I Wl r i, dig y c = 3) ∧ (∀ c ∈ TcOf I w Wl r i, dig y c ≠ 3)
  let X : ℕ → ℕ := fun y => ((Finset.range m).filter (ev y)).card

  have hL : ∀ i, LcOf I Wl r i ⊆ Finset.range D := fun i c hc => by
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_range.mpr (rk_lt_DC I _ (LN_sub_colSet I _ c' hc'))
  have hT : ∀ i, TcOf I w Wl r i ⊆ Finset.range D := fun i c hc => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_range.mpr (rk_lt_DC I _ (wN_mem I w hw u (Finset.mem_filter.mp hu).2))
  have hLk : ∀ i, (LcOf I Wl r i).card ≤ k := fun i => by
    refine Finset.card_image_le.trans ?_
    unfold LN; split_ifs with h
    · exact hML _
    · simp
  have hTr : ∀ i, (TcOf I w Wl r i).card ≤ r := fun i => by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    unfold leafSet; exact Finset.card_image_le.trans (by simp)
  have hsa := succ_avg D m k r (LcOf I Wl r) (TcOf I w Wl r) hL hT hLk hTr

  have hsc : sC I k Δ₁ w r Wl ≤ ((Finset.range m).filter
      (fun i => Disjoint (LcOf I Wl r i) (TcOf I w Wl r i))).card := by
    unfold sC
    rw [hlen, Nat.mul_div_cancel _ (by omega)]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨hi.1, ?_⟩
    obtain ⟨_, hcl⟩ := hi.2
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, e⟩ := Finset.mem_image.mp hx'
    have hu' := Finset.mem_filter.mp hu
    have e' := rk_inj I _ _ (wN_mem I w hw u hu'.2) (LN_sub_colSet I _ c hc) e
    have hil : (i + 1) * (r + 1) ≤ Wl.length := by rw [hlen]; exact Nat.mul_le_mul_right _ hi.1
    have := hcl u (leaf_mem_take Wl r i u hil hu'.1)
    rw [e'] at this
    exact this hc

  have hgood : ∀ y, θ ≤ (X y : ℝ) → goodR I Wl r m ℓ q (palR D y) := fun y hy => by
    refine ⟨w, hw, (Finset.range m).filter (ev y), Finset.filter_subset _ _, by
      show 2 * m * q ≤ (X y : ℝ) - r * ℓ
      linarith, fun i hi => ?_⟩
    have hi' := Finset.mem_filter.mp hi
    have hi1 := Finset.mem_range.mp hi'.1
    obtain ⟨h1, h2⟩ := hi'.2
    refine ⟨fun c hc => ⟨rk_lt_DC I _ (LN_sub_colSet I _ c hc), h1 _ (Finset.mem_image_of_mem _ hc)⟩,
      fun u hu => fun hp => ?_⟩
    have hil : (i + 1) * (r + 1) ≤ Wl.length := by rw [hlen]; exact Nat.mul_le_mul_right _ hi1
    have hun : u < I.n := Finset.mem_range.mp (leafSet_sub Wl r i I.n hlt hil hu)
    exact h2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hun⟩)) hp.2
  have hpt : ∀ y, ((X y : ℝ) - θ) / m ≤ (if goodR I Wl r m ℓ q (palR D y) then (1 : ℝ) else 0) := by
    intro y
    have hXm : (X y : ℝ) ≤ m := by
      have : X y ≤ m := (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    split_ifs with hg
    · rw [div_le_one hm']; linarith
    · have : (X y : ℝ) < θ := lt_of_not_ge (fun h => hg (hgood y h))
      apply div_nonpos_of_nonpos_of_nonneg (by linarith) hm'.le
  have hpos : (0 : ℝ) < 4 ^ D := by positivity
  have hsum : ∑ y ∈ Finset.range (4 ^ D), ((X y : ℝ) - θ) / m ≤
      ∑ y ∈ Finset.range (4 ^ D), (if goodR I Wl r m ℓ q (palR D y) then (1 : ℝ) else 0) :=
    Finset.sum_le_sum (fun y _ => hpt y)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hsc' : (sC I k Δ₁ w r Wl : ℝ) ≤ ((Finset.range m).filter
      (fun i => Disjoint (LcOf I Wl r i) (TcOf I w Wl r i))).card := by exact_mod_cast hsc
  have hpi : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r := by positivity
  have h1 : (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * sC I k Δ₁ w r Wl ≤
      (∑ y ∈ Finset.range (4 ^ D), (X y : ℝ)) / 4 ^ D :=
    (mul_le_mul_of_nonneg_left hsc' hpi).trans hsa
  rw [mul_div_assoc']
  rw [le_div_iff₀ hpos]
  rw [div_le_iff₀ hm'] at hsum
  rw [le_div_iff₀ hpos] at h1
  push_cast at hsum h1 ⊢
  nlinarith

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

section
variable {I : ListInstance} {W : ℕ}

theorem const0b_ht (σ0 : ℕ → ℤ) (hB : Base I σ0) (hWk : WOK I W) (t : ℕ) (ht : t < 16) :
    SHT W (CONST0 (60 + t)) (· = σ0) (fun σ => Fr (fun a => (180 ≤ a ∧ a ≤ 181) ∨ Slot I t a) σ0 σ ∧
      AH I σ t I.n (fun _ => 0)) (CCONST0 I.n) := by
  have hW := hWk; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g8 := zArr_ge I t
  have l8 := zArr_lt I t ht
  have r40 : σ0 40 = I.n := hB.hR.h40
  have r60 : σ0 (60 + t) = zArr I t := hB.hR.hG.harr t ht
  have hm := map_ht (W := W) 180 181 (.v 40) (.v (60 + t)) (.asg 181 (.c 0)) (fun a => 180 ≤ a ∧ a ≤ 181) σ0 I.n
    (zArr I t) (fun _ => 0) ((Ex.c 0).size + 1)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (fun a ha => by omega) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 40 (by omega), r40],
      by simp [Ex.ok]; omega, by simp only [Ex.eval]; rw [hf (60 + t) (by omega), r60]⟩)
    (by omega) (by omega) (by omega)
    (fun u hu σ1 hf h180 => by
      refine (asgE (W := W) 181 (.c 0) σ1 (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])).mono
        (fun _ h => h) (fun σ' e => ⟨fun a ha => ?_, by rw [e]; simp [Ex.eval]⟩) le_rfl
      rw [e, Function.update_of_ne (fun h' => ha ⟨by omega, by omega⟩)])
  refine hm.mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => hf a (fun h' => ha (by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, by omega⟩)), fun j hj => hv j hj⟩) le_rfl

end

def INITT : St := .seq (.asg 46 (.c 0)) (.seq (.asg 52 (.c 0)) (CONST0 (60 + 7)))

def XIN (I : ListInstance) (a : ℕ) : Prop := a = 46 ∨ a = 52 ∨ (180 ≤ a ∧ a ≤ 181) ∨ Slot I 7 a

def CINITT (n : ℕ) : ℕ := ((Ex.c 0).size + 1) + (((Ex.c 0).size + 1) + CCONST0 n)

section
variable {I : ListInstance} {W : ℕ}

theorem initt_ht (σ0 : ℕ → ℤ) (hB : Base I σ0) (hWk : WOK I W) (hEN : AH I σ0 15 I.n (fun u => (eN I u : ℤ))) :
    SHT W INITT (· = σ0) (fun σ => Fr (XIN I) σ0 σ ∧ CW I [] W σ ∧ σ 46 = 0) (CINITT I.n) := by
  have g7 := zArr_ge I 7; have l7 := zArr_lt I 7 (by norm_num)
  have d79 := zArr_disj I 7 9 (by norm_num); have d715 := zArr_disj I 7 15 (by norm_num)
  have hzs : zS I = zL I + 2 := rfl
  have := zArr_ge I 0; have := zArr_ge I 1; have := zArr_ge I 2; have := zArr_ge I 3; have := zArr_ge I 4
  have := zArr_ge I 5
  refine seqE (asgE 46 (.c 0) σ0 (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])) ?_
  set σ1 := Function.update σ0 46 ((Ex.c 0).eval σ0)
  refine seqE (asgE 52 (.c 0) σ1 (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])) ?_
  set σ2 := Function.update σ1 52 ((Ex.c 0).eval σ1)
  have F2 : Fr (fun a => a = 46 ∨ a = 52) σ0 σ2 := fun a ha => by
    simp only [σ2, σ1]
    rw [Function.update_of_ne (fun e => ha (Or.inr e)), Function.update_of_ne (fun e => ha (Or.inl e))]
  have hB2 : Base I σ2 := Base.fr I hB F2 (fun a ha => by
    unfold BaseA GBa Slot; have := zArr_ge I 0; have := zArr_ge I 1; omega)
  refine (const0b_ht σ2 hB2 hWk 7 (by norm_num)).mono (fun _ h => h) (fun σ ⟨hf, hz⟩ => ?_) le_rfl
  have F : Fr (XIN I) σ0 σ := fun a ha => by
    rw [hf a (fun h => ha (Or.inr (Or.inr h))), F2 a (fun h => ha (by
      rcases h with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]))]
  have hB3 : Base I σ := Base.fr I hB2 hf (fun a ha => by
    rcases ha with ha | ha
    · unfold BaseA GBa Slot; have := zArr_ge I 0; have := zArr_ge I 1; omega
    · unfold BaseA GBa Slot; unfold Slot at ha
      have := zArr_disj I 0 7 (by norm_num); have := zArr_disj I 1 7 (by norm_num)
      have := zArr_disj I 2 7 (by norm_num); have := zArr_disj I 3 7 (by norm_num)
      have := zArr_disj I 4 7 (by norm_num); have := zArr_disj I 5 7 (by norm_num)
      have := zArr_ge I 0; omega)
  have e46 : σ 46 = 0 := by
    rw [hf 46 (by unfold Slot; omega)]; simp [σ2, σ1, Ex.eval]
  have e52 : σ 52 = 0 := by
    rw [hf 52 (by unfold Slot; omega)]; simp [σ2, Ex.eval]
  refine ⟨F, ⟨⟨hB3, hWk, fun u hu => by rw [hz u hu]; simp⟩, by rw [e52]; simp, fun j hj => by simp at hj,
    List.nodup_nil, fun u hu => by simp at hu, hEN.fr I F (fun a ha => ?_)⟩, e46⟩
  unfold XIN Slot at ha; omega

end

def SEEDS (P : Program) : PS := .seq (.st (COPYX 0)) (.seq (.call P) (.st SPOST))

noncomputable def CSEEDS (I : ListInstance) (P : Program) (By : ℕ) : ℕ := CCOPYX (zL I) 0 + CCALLV P By I.n (zL I)

section
variable {I : ListInstance} {W : ℕ}

theorem seeds_ht (P : Program) (qS : Polynomial ℕ) (By E STEP cur : ℕ) (σ0 : ℕ → ℤ) (hB : Base I σ0)
    (hWk : WOK I W) (h43 : σ0 43 = cur) (h45 : σ0 45 = STEP) (hd : zN0 I ≤ cur)
    (hfresh : ∀ a, cur ≤ a → σ0 a = 0) (hn : 1 ≤ I.n)
    (hR : AllRunsBounded P qS (encList I) By) (hqE : qS.eval (bitSize (encList I)) ≤ E)
    (hST : 2 ^ E + zL I + CPof P + 1 ≤ STEP) (hroom : 4 * (2 ^ E + cur + CPof P) + 4 < 2 ^ W)
    (hroom2 : cur + STEP + zL I + 20 < 2 ^ W)
    (f : (ℕ → ℤ) → ℝ) (S : ℕ → Prop)
    (hS : ∀ a, S a → 16 ≤ a ∧ a < zN0 I ∧ (a < 100 ∨ 109 < a) ∧ a ≠ 20 ∧ a ≠ 43 ∧ a ≠ 190 ∧ a ≠ 191)
    (hfS : ∀ σ σ', (∀ a, S a → σ a = σ' a) → f σ = f σ') (V0 V1 : ℝ) (hV0 : V0 ≤ f σ0)
    (hV1 : V1 ≤ f (Function.update σ0 44 1)) :
    PSHT W (SEEDS P) (· = σ0)
      (fun σ => (∀ a, 16 ≤ a → a < cur → a ≠ 43 → a ≠ 44 → a ≠ 20 → a ≠ 190 → a ≠ 191 → (a < 100 ∨ 109 < a) →
          σ a = σ0 a) ∧ σ 43 = (cur + STEP : ℕ) ∧ (∀ a, cur + STEP ≤ a → σ a = 0) ∧
        (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I)))
      f (fun _ => ex By (fun d => if IsColoringOutput I (outputAfter P noOracle d (encList I) By) then V1 else V0))
      (0 + By) (CSEEDS I P By) := by
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hf : Inv16 f := Inv16_of' S (fun a h => (hS a h).1) hfS
  let gm : (ℕ → ℤ) → ℝ := fun _ => ex By (fun d =>
    if IsColoringOutput I (outputAfter P noOracle d (encList I) By) then V1 else V0)
  refine PSHT.seq (PSHT.st (P := (· = σ0)) (Q := fun σ => Fr (XCP cur) σ0 σ ∧ σ 20 = cur ∧
      σ cur = (zL I + 0 : ℕ) ∧ OutL cur (encList I ++ List.replicate 0 0) σ) (f := gm) (g := gm)
    (fun σ' e => ?_) (Inv16.const _) (Inv16.const _)) (PSHT.of_forall3 ?_)
  · subst σ'
    exact (copyx_ht I W cur 0 σ0 hB.hR.hG h43 hd (by omega) hfresh).mono (fun _ h => h)
      (fun σ h => ⟨h, le_rfl⟩) le_rfl
  rintro σ1 ⟨hf1, h20, hb0, hout⟩
  have nX : ∀ a, a < cur → a ≠ 20 → a ≠ 190 → a ≠ 191 → σ1 a = σ0 a := fun a h1 h2 h3 h4 =>
    hf1 a (by unfold XCP; omega)
  have hbp : BuildPost (encList I) cur σ1 := buildPost_of h20 (by rw [hb0]; simp; rfl)
    (by simpa using hout)
  have g0 := zArr_ge I 0; have l0 := zArr_lt I 0 (by norm_num); have hzs : zS I = zL I + 2 := rfl
  have hc := callv (W := W) I hn P (encList I) By qS cur STEP E σ1 hbp
    (by rw [nX 43 (by omega) (by norm_num) (by norm_num) (by norm_num), h43])
    (by rw [nX 45 (by omega) (by norm_num) (by norm_num) (by norm_num), h45])
    (by rw [nX 60 (by omega) (by norm_num) (by norm_num) (by norm_num)]; exact hB.hR.hG.harr 0 (by norm_num))
    (fun j hj => by
      rw [nX _ (by omega) (by omega) (by omega) (by omega)]
      exact hB.hR.hG.hx j hj)
    (by omega) (by omega) hR hqE hST hroom (by omega) f S
    (fun a ha => ⟨(hS a ha).1, by have := (hS a ha).2.1; omega, (hS a ha).2.2.1⟩) hfS
    (fun o => if IsColoringOutput I o then V1 else V0) (fun o => by
      have key : ∀ b : Prop, (fun a => S a → postS cur STEP σ1 b a = (if b then Function.update σ0 44 1 else σ0) a)
          = fun _ => True := by
        intro b; funext a; apply propext; simp only [iff_true]; intro ha
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS a ha
        unfold postS
        rw [Function.update_of_ne h5]
        by_cases h44 : a = 44
        · subst h44; rw [Function.update_self]
          split_ifs with hb
          · simp
          · rw [nX 44 (by omega) (by norm_num) (by norm_num) (by norm_num)]
        · rw [Function.update_of_ne h44, nX a (by omega) h4 h6 h7]
          split_ifs <;> simp [Function.update_of_ne h44]
      by_cases ho : IsColoringOutput I o
      · rw [if_pos ho]
        refine hV1.trans (le_of_eq (hfS _ _ (fun a ha => ?_)))
        have := congrFun (key (IsColoringOutput I o)) a
        simp only [eq_iff_iff, iff_true] at this
        rw [this ha, if_pos ho]
      · rw [if_neg ho]
        refine hV0.trans (le_of_eq (hfS _ _ (fun a ha => ?_)))
        have := congrFun (key (IsColoringOutput I o)) a
        simp only [eq_iff_iff, iff_true] at this
        rw [this ha, if_neg ho])
  refine hc.mono (fun _ h => h) (fun σ ⟨hfr, h43', hz', d, hd'⟩ => ⟨fun a h1 h2 h3 h4 h5 h6 h7 h8 => ?_,
      h43', hz', ?_⟩) hf hf (Inv16.const _) (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    le_rfl le_rfl
  · rw [hfr a h1 h2 h3 h4 h8, nX a h2 h5 h6 h7]
  · rw [hd']
    split_ifs with ho
    · obtain ⟨c, hc, _⟩ := ho; exact Or.inr ⟨rfl, c, hc⟩
    · left; exact nX 44 (by omega) (by norm_num) (by norm_num) (by norm_num)

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def TRIAL (k Dl R0 r : ℕ) (PSd PL PT : Program) : PS :=
  .seq (.st INITT) (.seq (SEEDS PSd) (.seq (CONST k Dl R0 r PL) (PS.ifEq (.v 46) (.c 0) (FIN PT) (.st .skip))))

noncomputable def CTRIAL (I : ListInstance) (k Dl R0 r m ℓ : ℕ) (PSd PL PT : Program) (BS Bx Bt : ℕ) : ℕ :=
  CINITT I.n + (CSEEDS I PSd BS + (forCost m (Ex.v 48).size (CSTEPc I k Dl R0 r (m * (r + 1)) Bx PL) +
    ((Ex.v 46).size + (Ex.c 0).size + (((Ex.c 0).size + (Ex.v 46).size + (CFIN I PT r ℓ Bt + 0 + 2)) + 0 + 2))))

noncomputable def KTRIAL (I : ListInstance) (k r m ℓ : ℕ) (BS Bx Bt : ℕ) : ℕ :=
  0 + ((0 + BS) + (m * (0 + (0 + KST I.n k r (m * (r + 1)) Bx)) +
    ((0 + (2 * DC I + 0)) + (0 + (ℓ * (I.n + 0) + (0 + Bt))))))

def Keep (I : ListInstance) (a : ℕ) : Prop :=
  BaseA I a ∨ Slot I 15 a ∨ a = 45 ∨ a = 48 ∨ a = 49 ∨ a = 54 ∨ a = 55 ∨ a = 57 ∨ a = 50 ∨ a = 56

structure TC (I : ListInstance) (W m ℓ r STEP cur : ℕ) (σ : ℕ → ℤ) : Prop where
  hB : Base I σ
  hW : WOK I W
  hEN : AH I σ 15 I.n (fun u => (eN I u : ℤ))
  h45 : σ 45 = STEP
  h48 : σ 48 = m
  h49 : σ 49 = ℓ
  h54 : σ 54 = (r * ℓ : ℕ)
  h55 : σ 55 = r
  h57 : σ 57 = r + 1
  h43 : σ 43 = cur
  hd : zN0 I ≤ cur
  hfresh : ∀ a, cur ≤ a → σ a = 0

theorem keep_lt (I : ListInstance) (a : ℕ) (h : Keep I a) : 16 ≤ a ∧ a < zN0 I ∧ (a < 100 ∨ zArr I 0 ≤ a) := by
  have := zArr_ge I 0; have := zArr_lt I 15 (by norm_num); have := zArr_ge I 15
  have l : ∀ t, t < 16 → zArr I t + zS I ≤ zN0 I := fun t ht => zArr_lt I t ht
  have g : ∀ t, zArr I 0 ≤ zArr I t := fun t => by unfold zArr; nlinarith
  have := l 0 (by norm_num); have := l 1 (by norm_num); have := l 2 (by norm_num); have := l 3 (by norm_num)
  have := l 4 (by norm_num); have := l 5 (by norm_num); have := g 1; have := g 2; have := g 3; have := g 4
  have := g 5; have := g 15; have hzs : zS I = zL I + 2 := rfl
  unfold Keep BaseA GBa Slot at h; omega

theorem TC.of_keep {I : ListInstance} {W m ℓ r STEP cur cur' : ℕ} {σ0 σ : ℕ → ℤ} (h : TC I W m ℓ r STEP cur σ0)
    (hk : ∀ a, Keep I a → σ a = σ0 a) (h43 : σ 43 = cur') (hd : cur ≤ cur') (hfr : ∀ a, cur' ≤ a → σ a = 0) :
    TC I W m ℓ r STEP cur' σ := by
  have hfr' : Fr (fun a => ¬ Keep I a) σ0 σ := fun a ha => hk a (not_not.mp ha)
  refine ⟨Base.fr I h.hB hfr' (fun a ha hb => ha (Or.inl hb)), h.hW,
    h.hEN.fr I hfr' (fun a ha => by
      have hn := n_lt_zL I; have hzs : zS I = zL I + 2 := rfl
      by_contra hc
      exact ha (Or.inr (Or.inl (by unfold Slot; omega)))), by rw [hk 45 (by unfold Keep; tauto)]; exact h.h45,
    by rw [hk 48 (by unfold Keep; tauto)]; exact h.h48, by rw [hk 49 (by unfold Keep; tauto)]; exact h.h49,
    by rw [hk 54 (by unfold Keep; tauto)]; exact h.h54, by rw [hk 55 (by unfold Keep; tauto)]; exact h.h55,
    by rw [hk 57 (by unfold Keep; tauto)]; exact h.h57, h43, le_trans h.hd hd, hfr⟩

noncomputable def gSeed (P : Program) (I : ListInstance) (By : ℕ) (V0 : ℝ) : ℝ :=
  ex By (fun d => if IsColoringOutput I (outputAfter P noOracle d (encList I) By) then 1 else V0)

theorem F1_palSt (I : ListInstance) (Wl : List ℕ) (r m ℓ : ℕ) (K q : ℝ) (σ : ℕ → ℤ) (y : ℕ) :
    F1 I Wl r m ℓ K q (palSt I σ y) =
      if σ 44 = 1 then 1 else if goodR I Wl r m ℓ q (palR (DC I) y) then K * q ^ ℓ else 0 := by
  have g12 := zArr_ge I 12
  have e44 : palSt I σ y 44 = σ 44 := by unfold palSt; rw [if_neg (by omega)]
  have hR : (fun c => c < DC I ∧ palSt I σ y (zArr I 12 + c) = 1) = palR (DC I) y := by
    funext c; apply propext; unfold palR palSt
    constructor
    · rintro ⟨hc, h1⟩; rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left] at h1
      refine ⟨hc, ?_⟩; by_contra hn; rw [if_neg hn] at h1; norm_num at h1
    · rintro ⟨hc, h3⟩; refine ⟨hc, ?_⟩; rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, if_pos h3]
  unfold F1; rw [e44, hR]

end KColoringFaster.ListBootstrap.BS

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem keep_not_XIN (I : ListInstance) (a : ℕ) (hk : Keep I a) : ¬ XIN I a := by
  have hA : 400 ≤ zA I := by unfold zA; omega
  have hzs : zS I = zL I + 2 := rfl
  intro h
  unfold Keep BaseA GBa Slot at hk; unfold XIN Slot at h; simp only [zArr] at hk h; omega

theorem keep_not_XCO (I : ListInstance) (c0 a : ℕ) (hc : zN0 I ≤ c0) (hk : Keep I a) : ¬ XCO I c0 a := by
  have hA : 400 ≤ zA I := by unfold zA; omega
  have hzs : zS I = zL I + 2 := rfl
  intro h
  unfold Keep BaseA GBa Slot at hk
  unfold XCO XSTP XEX XS' XLF XS XL Slot at h; simp only [zArr, zN0] at hk h hc; omega

theorem keep_not_XFIN (I : ListInstance) (c0 a : ℕ) (hc : zN0 I ≤ c0) (hk : Keep I a) : ¬ XFIN I c0 a := by
  have hA : 400 ≤ zA I := by unfold zA; omega
  have hn := n_lt_zL I; have hzs : zS I = zL I + 2 := rfl
  intro h
  unfold Keep BaseA GBa Slot at hk
  unfold XFIN XPL XF1 XBR XS XAF XTB Slot at h; simp only [zArr, zN0] at hk h hc; omega

theorem cwa_props (I : ListInstance) (a : ℕ) (h : CWa I a) :
    16 ≤ a ∧ a < zN0 I ∧ a ≠ 43 ∧ a ≠ 44 ∧ a ≠ 20 ∧ a ≠ 190 ∧ a ≠ 191 ∧ (a < 100 ∨ 109 < a) := by
  have hA : 400 ≤ zA I := by unfold zA; omega
  have hzs : zS I = zL I + 2 := rfl
  unfold CWa CPa BaseA GBa Slot at h; simp only [zArr, zN0] at h ⊢; omega

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def TPost (I : ListInstance) (W m ℓ r STEP cur TS : ℕ) (σ0 σ : ℕ → ℤ) : Prop :=
  ∃ cur', cur ≤ cur' ∧ cur' ≤ cur + TS ∧ TC I W m ℓ r STEP cur' σ ∧ (∀ a, Keep I a → σ a = σ0 a) ∧
    (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I))

theorem keep_r (I : ListInstance) : Keep I 45 ∧ Keep I 48 ∧ Keep I 49 ∧ Keep I 54 ∧ Keep I 55 ∧ Keep I 57 :=
  ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩

theorem keep_50 (I : ListInstance) : Keep I 50 ∧ Keep I 56 :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))⟩

section
variable {I : ListInstance} {W : ℕ}

theorem trial_gen (k Dl R0 r m ℓ : ℕ) (PSd PL PT : Program) (qS pL qL pT qT : Polynomial ℕ) (C : ℝ)
    (TT : ListQInstance → ℝ) (BS Bx Bt ES EL ET STEP cur : ℕ) (σ0 : ℕ → ℤ) (hT : TC I W m ℓ r STEP cur σ0)
    (hn : 1 ≤ I.n)
    (hRS : AllRunsBounded PSd qS (encList I) BS) (hqS : qS.eval (bitSize (encList I)) ≤ ES)
    (hSTS : 2 ^ ES + zL I + CPof PSd + 1 ≤ STEP) (hroomS : 4 * (2 ^ ES + cur + CPof PSd) + 4 < 2 ^ W)
    (hroomS2 : cur + STEP + zL I + 20 < 2 ^ W)
    (hE : StepEnv I W k Dl R0 r (m * (r + 1)) PL pL qL C Bx EL STEP (cur + STEP)) (hmW : m + 2 < 2 ^ W)
    (hF : FE I W PT pT qT TT (r * ℓ) Bt ET STEP (cur + STEP)) (hℓW : ℓ + 2 < 2 ^ W) (hm : 1 ≤ m) (hrm : r * ℓ ≤ m)
    (K q : ℝ) (hK0 : 0 ≤ K) (hK1 : K ≤ 1 - expErr 1 I.n) (hq0 : 0 ≤ q)
    (Φ : ℤ → ℤ → List ℕ → ℝ) (G : ℤ → List ℕ → ℕ → List ℕ → ℝ)
    (hM : StepMath I k Dl R0 r (m * (r + 1)) Φ G)
    (hskip : ∀ b s l, b ≠ 1 → s ≠ 0 → Φ b s l ≤ 0)
    (hfin : ∀ b (Wl : List ℕ), b ≠ 1 → Wl.Nodup → (∀ u ∈ Wl, u < I.n) → Wl.length = m * (r + 1) →
      Φ b 0 Wl ≤ K * q ^ ℓ * ((∑ y ∈ Finset.range (4 ^ DC I),
        (if goodR I Wl r m ℓ q (palR (DC I) y) then (1 : ℝ) else 0)) / 4 ^ DC I)) :
    PSHT W (TRIAL k Dl R0 r PSd PL PT) (· = σ0)
      (TPost I W m ℓ r STEP cur (STEP + k ^ (m * (r + 1)) * STEP + STEP) σ0) f44
      (fun _ => gSeed PSd I BS (Φ (σ0 44) 0 [])) (KTRIAL I k r m ℓ BS Bx Bt)
      (CTRIAL I k Dl R0 r m ℓ PSd PL PT BS Bx Bt) := by
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hB := hT.hB; have hWk := hT.hW; have hd := hT.hd
  set V0 := Φ (σ0 44) 0 []
  refine PSHT.seq (PSHT.st (P := (· = σ0)) (Q := fun σ => Fr (XIN I) σ0 σ ∧ CW I [] W σ ∧ σ 46 = 0)
    (f := fun _ => gSeed PSd I BS V0) (g := fun _ => gSeed PSd I BS V0) (fun σ' e => ?_) (Inv16.const _)
    (Inv16.const _)) (PSHT.of_forall3 ?_)
  · subst σ'; exact (initt_ht σ0 hB hWk hT.hEN).mono (fun _ h => h) (fun σ h => ⟨h, le_rfl⟩) le_rfl
  rintro σ1 ⟨hf1, hCW1, h46⟩
  have k1 : ∀ a, Keep I a → σ1 a = σ0 a := fun a ha => hf1 a (keep_not_XIN I a ha)
  have nX1 : ∀ a, 16 ≤ a → a < 46 → σ1 a = σ0 a := fun a h1 h2 => hf1 a (by
    unfold XIN Slot; have := zArr_ge I 7; omega)
  have e44 : σ1 44 = σ0 44 := nX1 44 (by norm_num) (by norm_num)
  have hfr1 : ∀ a, cur ≤ a → σ1 a = 0 := fun a ha => by
    rw [hf1 a (by unfold XIN Slot; have := zArr_lt I 7 (by norm_num); have := zArr_ge I 7; omega)]
    exact hT.hfresh a ha

  let fS : (ℕ → ℤ) → ℝ := fun σ => Φ (σ 44) (σ 46) []
  have hs := seeds_ht PSd qS BS ES STEP cur σ1 hCW1.hC.hB hWk
    (by rw [nX1 43 (by norm_num) (by norm_num)]; exact hT.h43)
    (by rw [nX1 45 (by norm_num) (by norm_num)]; exact hT.h45) hd hfr1 hn hRS hqS hSTS hroomS hroomS2
    fS (fun a => a = 44 ∨ a = 46) (fun a ha => by rcases ha with rfl | rfl <;> omega)
    (fun σ σ' h => by simp only [fS, h 44 (Or.inl rfl), h 46 (Or.inr rfl)]) V0 1
    (by simp only [fS, V0, e44, h46]; exact le_rfl)
    (by simp only [fS, Function.update_self]; rw [hM.H0])
  have hfS : Inv16 fS := Inv16_of' (fun a => a = 44 ∨ a = 46) (fun a ha => by rcases ha with rfl | rfl <;> omega)
    (fun σ σ' h => by simp only [fS, h 44 (Or.inl rfl), h 46 (Or.inr rfl)])
  have h52 : σ1 52 = 0 := by rw [hCW1.h52]; rfl
  refine PSHT.seq (hs.mono (fun _ h => h) (fun _ h => h) hfS (phiV_inv I Φ) (Inv16.const _) (Inv16.const _)
    (fun σ ⟨hfr, _, _, _⟩ => le_of_eq ?_) (fun _ _ => le_rfl) le_rfl le_rfl) (PSHT.of_forall3 ?_)
  · have : σ 52 = 0 := by
      rw [hfr 52 (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), h52]
    simp only [fS, phiV, WlOf, this]; rfl
  rintro σ2 ⟨hfr2, h43_2, hz2, hfo2⟩
  have k2 : ∀ a, Keep I a → σ2 a = σ1 a := fun a ha => by
    obtain ⟨h1, h2, h3⟩ := keep_lt I a ha
    have hA : 400 ≤ zA I := by unfold zA; omega
    have g0 := zArr_ge I 0
    have hne : a ≠ 43 ∧ a ≠ 44 ∧ a ≠ 20 := by
      unfold Keep BaseA GBa Slot at ha; simp only [zArr] at ha; omega
    exact hfr2 a h1 (by omega) hne.1 hne.2.1 hne.2.2 (by omega) (by omega) (by omega)
  have hCW2 : CW I [] W σ2 := hCW1.fr (X := fun a => ¬ (16 ≤ a ∧ a < cur ∧ a ≠ 43 ∧ a ≠ 44 ∧ a ≠ 20 ∧ a ≠ 190 ∧
      a ≠ 191 ∧ (a < 100 ∨ 109 < a)))
    (fun a ha => hfr2 a (not_not.mp ha).1 (not_not.mp ha).2.1 (not_not.mp ha).2.2.1 (not_not.mp ha).2.2.2.1
      (not_not.mp ha).2.2.2.2.1 (not_not.mp ha).2.2.2.2.2.1 (not_not.mp ha).2.2.2.2.2.2.1
      (not_not.mp ha).2.2.2.2.2.2.2)
    (fun a ha hc => ha (by obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := cwa_props I a hc
                           exact ⟨p1, by omega, p3, p4, p5, p6, p7, p8⟩))
  have nX2 : ∀ a, 16 ≤ a → a < 100 → a ≠ 43 → a ≠ 44 → a ≠ 20 → σ2 a = σ1 a := fun a h1 h2 h3 h4 h5 =>
    hfr2 a h1 (by omega) h3 h4 h5 (by omega) (by omega) (Or.inl h2)
  have h46_2 : σ2 46 = 0 := by rw [nX2 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h46]
  have h48_2 : σ2 48 = m := by
    rw [nX2 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), k1 48 (keep_r I).2.1]
    exact hT.h48
  have h45_2 : σ2 45 = STEP := by
    rw [nX2 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), k1 45 (keep_r I).1]
    exact hT.h45
  have hSC : SC I W (m * (r + 1)) k STEP (cur + STEP) [] σ2 :=
    ⟨hCW2, ⟨cur + STEP, h43_2, le_rfl, fun _ => rfl, by omega, hz2⟩, h45_2, Or.inl h46_2⟩
  have hc := const_ht hE hM hmW σ2 hSC h46_2 h48_2
  refine PSHT.seq hc (PSHT.of_forall3 ?_)
  rintro σ3 ⟨⟨Wl, hS3, hl1, hl2, hfr3, hfo3, h48_3⟩, h47⟩
  have k3 : ∀ a, Keep I a → σ3 a = σ0 a := fun a ha => by
    rw [hfr3 a (keep_lt I a ha).1 (keep_not_XCO I (cur + STEP) a hE.hc0 ha), k2 a ha, k1 a ha]
  have hfo123 : σ3 44 = σ0 44 ∨ (σ3 44 = 1 ∧ ListColorable I) := by
    rcases hfo3 with h | h
    · rw [h]; rcases hfo2 with h' | h'
      · left; rw [h', e44]
      · right; exact h'
    · right; exact h
  obtain ⟨cur3, e43, hc3a, hc3c, hc3b, hfr3'⟩ := hS3.hcur
  have hW3 : WlOf I σ3 = Wl := wlOf_eq hS3.hCW
  refine PSHT.ifEq (T1 := CFIN I PT r ℓ Bt) (T2 := 0) (phiV_inv I Φ) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ _ => by simp [Ex.ok]) ?_ ?_
  · apply PSHT.of_forall3
    rintro σ' ⟨e, h0⟩; subst σ'
    have h0' : σ3 46 = 0 := by simpa [Ex.eval] using h0
    have hc0 : cur3 = cur + STEP := hc3c h0'
    have hlen := hl2 h0'
    have hFS : FS I W Wl r m ℓ (cur + STEP) STEP σ3 :=
      ⟨hS3.hCW, hlen, hm, h48_3, by rw [k3 49 (keep_r I).2.2.1]; exact hT.h49,
        by rw [k3 54 (keep_r I).2.2.2.1]; exact hT.h54, by rw [k3 55 (keep_r I).2.2.2.2.1]; exact hT.h55,
        by rw [k3 57 (keep_r I).2.2.2.2.2]; exact hT.h57, by rw [e43, hc0], hS3.h45,
        fun a ha => hfr3' a (by omega), hℓW⟩
    refine (fin_ht PT pT qT TT Bt ET STEP (cur + STEP) r m ℓ hF σ3 hFS K q hK0 hK1 hq0 hrm).mono (fun _ h => h)
      (fun σ ⟨hfr, ⟨c', h43', hca, hcb, hz'⟩, hfo⟩ => ⟨c', by omega, by omega,
        TC.of_keep hT (fun a ha => by rw [hfr a (keep_lt I a ha).1 (keep_not_XFIN I _ a hE.hc0 ha), k3 a ha])
          h43' (by omega) hz', fun a ha => by rw [hfr a (keep_lt I a ha).1 (keep_not_XFIN I _ a hE.hc0 ha), k3 a ha],
        by rcases hfo with h | h
           · rw [h]; exact hfo123
           · right; exact h⟩)
      f44_inv f44_inv (Inv16.const _) (phiV_inv I Φ) (fun _ _ => le_rfl) (fun σ e => ?_) le_rfl le_rfl
    subst σ
    simp only [phiV, hW3, h0']
    simp only [F1_palSt]
    by_cases hb : σ3 44 = 1
    · simp only [hb, if_true, hM.H0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; rw [div_self (by positivity)]
    · simp only [hb, if_false]
      refine (hfin _ Wl hb hS3.hCW.hnd hS3.hCW.hlt hlen).trans (le_of_eq ?_)
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp
  · apply PSHT.of_forall3
    rintro σ' ⟨e, h0⟩; subst σ'
    have h0' : σ3 46 ≠ 0 := by simpa [Ex.eval] using h0
    refine (PSHT.st (P := (· = σ3)) (Q := TPost I W m ℓ r STEP cur (STEP + k ^ (m * (r + 1)) * STEP + STEP) σ0)
      (f := f44) (g := phiV I Φ) (T := 0) (fun σ' e => ?_) f44_inv (phiV_inv I Φ)).mono (fun _ h => h)
      (fun _ h => h) f44_inv f44_inv (phiV_inv I Φ) (phiV_inv I Φ) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (Nat.zero_le _) le_rfl
    subst σ'
    refine (SHT.skip _).mono (fun _ h => h) (fun σ e => ?_) le_rfl
    subst σ
    refine ⟨⟨cur3, by omega, by omega, TC.of_keep hT k3 e43 (by omega) hfr3', k3, hfo123⟩, ?_⟩
    simp only [phiV, hW3, f44]
    by_cases hb : σ3 44 = 1
    · rw [if_pos hb, hb, hM.H0]
    · rw [if_neg hb]; exact hskip _ _ _ hb h0'

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

noncomputable def PhiA : ℤ → ℤ → List ℕ → ℝ := fun b _ _ => if b = 1 then 1 else 0
noncomputable def GAc : ℤ → List ℕ → ℕ → List ℕ → ℝ := fun b _ _ _ => if b = 1 then 1 else 0

theorem avg_const (n : ℕ) (c : ℝ) : (∑ _y ∈ Finset.range (2 ^ n), c) / 2 ^ n = c := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp

theorem one_sub_expErr_nonneg (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : 0 ≤ 1 - expErr c n := by
  unfold expErr
  have : Real.exp (-(c * (n : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith)
  linarith

theorem phiA_math (I : ListInstance) (k Dl R0 r M : ℕ) : StepMath I k Dl R0 r M PhiA GAc := by
  refine ⟨fun s l => by simp [PhiA], fun b l => by unfold PhiA; split_ifs <;> norm_num,
    fun b Wl hb _ _ => ?_, fun b Wl _ _ _ => le_rfl, fun b Wl _ _ _ => ?_, fun b Wl _ _ c _ _ T _ _ _ => ?_,
    fun b Wl _ _ c _ _ T _ _ _ => le_rfl⟩
  · simp only [PhiA, if_neg hb]; split_ifs
    · exact one_sub_expErr_nonneg 1 zero_le_one _
    · exact le_rfl
  · simp only [PhiA, GAc]; rw [avg_const]
  · simp only [GAc]; rw [avg_const]

theorem gSeed_A (P : Program) (I : ListInstance) (By : ℕ) (b : ℤ) (hb : b ≠ 1) :
    gSeed P I By (PhiA b 0 []) = coinFrac P (encList I) By (IsColoringOutput I) := by
  rw [coinFrac_eq_pr]; unfold gSeed PhiA pr; rw [if_neg hb]

theorem gSeed_ge (P : Program) (I : ListInstance) (By : ℕ) (V : ℝ) (hV : V ≤ 1) : V ≤ gSeed P I By V := by
  unfold gSeed
  calc V = ex By (fun _ => V) := (ex_const By V).symm
    _ ≤ _ := ex_mono (fun c => by split_ifs <;> linarith)

def BODY (TR : PS) : PS := .ite (.v 44) (.c 0) TR (.st .skip)
def LOOP (TR : PS) : PS := PS.forL 50 (.v 56) (BODY TR)

noncomputable def gLp (q : ℝ) (N j : ℕ) : (ℕ → ℤ) → ℝ := fun σ => if σ 44 = 1 then 1 else 1 - (1 - q) ^ (N - j)

theorem gLp_inv (q : ℝ) (N j : ℕ) : Inv16 (gLp q N j) := Inv16_of' (fun a => a = 44) (fun a h => by omega)
  (fun σ σ' h => by simp only [gLp, h 44 rfl])

def LInv (I : ListInstance) (W m ℓ r STEP c00 TS N : ℕ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ 56 = N ∧ (∃ cur, cur ≤ c00 + j * TS ∧ TC I W m ℓ r STEP cur σ) ∧ (σ 44 = 0 ∨ (σ 44 = 1 ∧ ListColorable I))

theorem TC.upd {I : ListInstance} {W m ℓ r STEP cur : ℕ} {σ : ℕ → ℤ} (h : TC I W m ℓ r STEP cur σ) (i : ℕ)
    (hi : i = 50 ∨ (58 ≤ i ∧ i < 60)) (z : ℤ) : TC I W m ℓ r STEP cur (Function.update σ i z) := by
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hfr : Fr (· = i) σ (Function.update σ i z) := fun a ha => Function.update_of_ne ha _ _
  have hA : 400 ≤ zA I := by unfold zA; omega
  refine ⟨Base.fr I h.hB hfr (fun a ha hb => by
      subst ha; unfold BaseA GBa Slot at hb; simp only [zArr] at hb; omega),
    h.hW, h.hEN.fr I hfr (fun a ha => by subst ha; have := zArr_ge I 15; omega),
    by rw [hfr 45 (by omega)]; exact h.h45, by rw [hfr 48 (by omega)]; exact h.h48,
    by rw [hfr 49 (by omega)]; exact h.h49, by rw [hfr 54 (by omega)]; exact h.h54,
    by rw [hfr 55 (by omega)]; exact h.h55, by rw [hfr 57 (by omega)]; exact h.h57,
    by rw [hfr 43 (by omega)]; exact h.h43, h.hd, fun a ha => by rw [hfr a (by have := h.hd; omega)]; exact h.hfresh a ha⟩

section
variable {I : ListInstance} {W : ℕ}

theorem loop_ht (TR : PS) (m ℓ r STEP c00 TS N : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (KT TT : ℕ)
    (hNW : N + 2 < 2 ^ W)
    (hTR : ∀ j, j < N → ∀ cur, cur ≤ c00 + j * TS → ∀ σ0, TC I W m ℓ r STEP cur σ0 → σ0 44 = 0 →
      PSHT W TR (· = σ0) (TPost I W m ℓ r STEP cur TS σ0) f44 (fun _ => q) KT TT)
    (σS : ℕ → ℤ) (hS : TC I W m ℓ r STEP c00 σS) (h56 : σS 56 = N)
    (h44 : σS 44 = 0 ∨ (σS 44 = 1 ∧ ListColorable I)) :
    PSHT W (LOOP TR) (· = σS) (fun σ => LInv I W m ℓ r STEP c00 TS N N σ ∧ σ 50 = N)
      (gLp q N N) (gLp q N 0) (N * KT) (forCost N (Ex.v 56).size ((Ex.v 44).size + (Ex.c 0).size + (TT + 0 + 2))) := by
  apply PSHT.forL N (LInv I W m ℓ r STEP c00 TS N) (fun j => gLp q N j) (by norm_num) (by simp [Ex.depth]) hNW
  · intro σ e; subst σ
    refine ⟨by rw [Function.update_of_ne (by norm_num)]; exact h56, ⟨c00, by omega, hS.upd 50 (Or.inl rfl) 0⟩,
      by rw [Function.update_of_ne (by norm_num)]; exact h44⟩
  · intro j σ _ h
    exact ⟨by simp [Ex.ok], by simp [Ex.eval, h.1]⟩
  · intro j σ z ⟨h1, ⟨cur, hc, hT⟩, h2⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num)]; exact h1, ⟨cur, hc, hT.upd 50 (Or.inl rfl) z⟩,
      by rw [Function.update_of_ne (by norm_num)]; exact h2⟩
  · intro j; exact gLp_inv q N j
  · intro j σ z; simp only [gLp]; rw [Function.update_of_ne (by norm_num)]
  · intro j hj
    refine PSHT.ite (T1 := TT) (T2 := 0) (gLp_inv q N j) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ _ => by simp [Ex.ok]) ?_ ?_
    · apply PSHT.of_forall3
      rintro σ0 ⟨⟨⟨h56', ⟨cur, hcur, hT⟩, hfo⟩, h50⟩, hle⟩
      have h44' : σ0 44 = 0 := by
        simp only [Ex.eval] at hle
        rcases hfo with h | h
        · exact h
        · rw [h.1] at hle; norm_num at hle
      have hb : 0 ≤ (1 - q) ^ (N - (j + 1)) := pow_nonneg (by linarith) _
      have ht := PSHT.affine (hTR j hj cur hcur σ0 hT h44') (1 - (1 - q) ^ (N - (j + 1))) ((1 - q) ^ (N - (j + 1))) hb
      refine ht.mono (fun _ h => h) (fun σ ⟨cur', hc1, hc2, hT', hk, hfo'⟩ => ⟨⟨?_, ⟨cur', ?_, hT'⟩, ?_⟩, ?_⟩)
        (Inv16_of' (fun a => a = 44) (fun a h => by omega) (fun σ σ' h => by simp only [f44, h 44 rfl]))
        (gLp_inv q N (j + 1)) (Inv16.const _) (gLp_inv q N j) (fun σ _ => ?_) (fun σ e => ?_) le_rfl le_rfl
      · rw [hk 56 (keep_50 I).2]; exact h56'
      · have : (j + 1) * TS = j * TS + TS := by ring
        omega
      · rcases hfo' with h | h
        · left; rw [h, h44']
        · right; exact h
      · rw [hk 50 (keep_50 I).1]; exact h50
      · simp only [gLp, f44]
        split_ifs <;> linarith
      · subst σ
        simp only [gLp, h44', show ((0 : ℤ) = 1) = False from by norm_num, if_false]
        have hNj : N - j = (N - (j + 1)) + 1 := by omega
        rw [hNj, pow_succ]; linarith
    · apply PSHT.of_forall3
      rintro σ0 ⟨⟨⟨h56', ⟨cur, hcur, hT⟩, hfo⟩, h50⟩, hle⟩
      have h44' : σ0 44 = 1 := by
        simp only [Ex.eval] at hle
        rcases hfo with h | h
        · rw [h] at hle; norm_num at hle
        · exact h.1
      refine (PSHT.st (P := (· = σ0)) (Q := fun σ => LInv I W m ℓ r STEP c00 TS N (j + 1) σ ∧ σ 50 = j)
        (f := gLp q N (j + 1)) (g := gLp q N j) (T := 0) (fun σ' e => ?_) (gLp_inv q N (j + 1))
        (gLp_inv q N j)).mono (fun _ h => h) (fun _ h => h) (gLp_inv q N (j + 1)) (gLp_inv q N (j + 1))
        (gLp_inv q N j) (gLp_inv q N j) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (Nat.zero_le _) le_rfl
      subst σ'
      refine (SHT.skip _).mono (fun _ h => h) (fun σ e => ?_) le_rfl
      subst σ
      refine ⟨⟨⟨h56', ⟨cur, ?_, hT⟩, hfo⟩, h50⟩, ?_⟩
      · have : (j + 1) * TS = j * TS + TS := by ring
        omega
      · simp only [gLp, h44', if_true]; exact le_rfl

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem PSHT.post_const {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : PSHT W s P Q f g K T) (f' : (ℕ → ℤ) → ℝ) (hf' : Inv16 f') (c : ℝ) (hQ : ∀ σ, Q σ → c ≤ f' σ) :
    PSHT W s P Q f' (fun _ => c) K T := by
  intro m hm
  obtain ⟨h1, _⟩ := h m hm
  refine ⟨h1, fun F hF => ?_⟩
  calc c = ex (m.coinsRead + K) (fun _ => c) := (ex_const _ _).symm
    _ ≤ _ := ex_mono (fun c' => by
      obtain ⟨m', e, ⟨σ, hQσ, hA⟩, _, _⟩ := h1 (extendCoins c')
      have := Exec.det (hF (extendCoins c')) e
      rw [this, ← hf' σ m'.reg hA]; exact hQ σ hQσ)

def Fin44 (I : ListInstance) (σ : ℕ → ℤ) : Prop := σ 44 = 0 ∨ (σ 44 = 1 ∧ ListColorable I)

def QM (I : ListInstance) (W : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ b : ℤ, (b = 0 ∨ (b = 1 ∧ ListColorable I)) ∧ PostS W [b] σ

def OUTP : St := .seq (.asg 19 (.c 24)) (.seq (.wr (.c 24) (.c 1)) (.wr (.c 25) (.v 44)))

theorem goodPot_nonneg (W : ℕ) (G : List ℤ → Prop) (σ : ℕ → ℤ) : 0 ≤ goodPot W G σ := by
  unfold goodPot; split_ifs <;> norm_num

theorem outp_ht (I : ListInstance) (W : ℕ) (hW : 64 < 2 ^ W) :
    PSHT W (.st OUTP) (Fin44 I) (QM I W) (goodPot W (· = [1])) f44 0 OUTP.cost := by
  apply PSHT.st _ (goodPot_inv16 W _) f44_inv
  intro σ0 h0
  apply SHT.of_wp (by decide) _ le_rfl
  intro σ e; subst e
  have h24 : ((24 : ℤ)).natAbs < 2 ^ W := by rw [show ((24 : ℤ)).natAbs = 24 from rfl]; omega
  have h1 : ((1 : ℤ)).natAbs < 2 ^ W := by rw [show ((1 : ℤ)).natAbs = 1 from rfl]; omega
  have h25 : ((25 : ℤ)).natAbs < 2 ^ W := by rw [show ((25 : ℤ)).natAbs = 25 from rfl]; omega
  have t24 : (24 : ℤ).toNat = 24 := rfl
  have t25 : (25 : ℤ).toNat = 25 := rfl
  have hP : PostS W [σ 44] (Function.update (Function.update (Function.update σ 19 24) 24 1) 25 (σ 44)) :=
    postS_mk W _ _ (by simp) (by simp) (by simp) hW
  simp only [OUTP, wp, Ex.ok, Ex.eval, t24, t25]
  refine ⟨by norm_num, h24, h24, h1, by norm_num, h25, by norm_num, by norm_num, ?_⟩
  have e44 : (Function.update (Function.update σ 19 24) 24 1) 44 = σ 44 := by simp
  rw [e44]
  refine ⟨⟨σ 44, h0, hP⟩, ?_⟩
  unfold f44
  split_ifs with hb
  · unfold goodPot; rw [if_pos ⟨[σ 44], hP, by rw [hb]⟩]
  · exact goodPot_nonneg W _ _

theorem coinFrac_one_all (P : Program) (x : List ℤ) (B : ℕ) (G : List ℤ → Prop)
    (h : 1 ≤ coinFrac P x B G) (c : Fin B → Bool) : G (outputAfter P noOracle (extendCoins c) x B) := by
  by_contra hc
  unfold coinFrac at h
  have hlt : (Finset.univ.filter fun c : Fin B → Bool => G (outputAfter P noOracle (extendCoins c) x B)).card <
      (Finset.univ : Finset (Fin B → Bool)).card := by
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun hs => hc ?_⟩
    have := hs (Finset.mem_univ c)
    exact (Finset.mem_filter.mp this).2
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlt
  have hpos : (0 : ℝ) < 2 ^ B := by positivity
  rw [le_div_iff₀ hpos, one_mul] at h
  have : ((Finset.univ.filter fun c : Fin B → Bool => G (outputAfter P noOracle (extendCoins c) x B)).card : ℝ)
      < 2 ^ B := by exact_mod_cast hlt
  linarith

section
variable {I : ListInstance} {W : ℕ}

theorem small_ht (P : Program) (p q : Polynomial ℕ) (TT : ListQInstance → ℝ)
    (hTB : RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I) TT
      (expErr 1) zeroErr)
    (E STEP cur : ℕ) (σ0 : ℕ → ℤ) (h : PC I (fun _ => False) W (fun _ => False) σ0) (hA : AFS I ∅ σ0)
    (hEF : ∀ v, v < I.n → σ0 (zArr I 10 + v) = 0) (h43 : σ0 43 = cur) (h45 : σ0 45 = STEP)
    (hd : zN0 I ≤ cur) (hfresh : ∀ a, cur ≤ a → σ0 a = 0) (h44 : σ0 44 = 0)
    (hqE : q.eval (bitSize (encListQ (JQ I ∅ (fun _ => False)))) ≤ E)
    (hST : 2 ^ E + 2 * zL I + CPof P + 1 ≤ STEP) (hroom : 4 * (2 ^ E + cur + CPof P) + 4 < 2 ^ W)
    (hroom2 : cur + STEP + 3 * zL I + 100 < 2 ^ W) :
    PSHT W (CALLTB P) (· = σ0) (Fin44 I) f44
      (fun _ => if ListColorable I then 1 - expErr 1 I.n else 0)
      (0 + budget p (encListQ (JQ I ∅ (fun _ => False))) (TT (JQ I ∅ (fun _ => False))))
      (CTBS I + CCALL P (budget p (encListQ (JQ I ∅ (fun _ => False))) (TT (JQ I ∅ (fun _ => False))))) := by
  have hJ := hTB (JQ I ∅ (fun _ => False)) trivial
  have hc := calltb_ht P q (budget p (encListQ (JQ I ∅ (fun _ => False))) (TT (JQ I ∅ (fun _ => False))))
    E STEP cur σ0 h ∅ hA hEF h43 h45 hd hfresh hJ.1 hqE hST hroom hroom2
  refine hc.mono (fun _ h => h) (fun σ ⟨_, _, _, d, hd'⟩ => ?_) f44_inv f44_inv (Inv16.const _)
    (Inv16.const _) (fun _ _ => le_rfl) (fun σ e => ?_) le_rfl le_rfl
  · unfold Fin44; rw [hd']
    split_ifs with ho
    · right; refine ⟨rfl, colorable_of_JQ I ∅ (fun _ => False) ?_⟩
      exact rdb_no_one' hTB (JQ I ∅ (fun _ => False)) trivial _ le_rfl d ho
    · left; exact h44
  · subst σ
    rw [h44, gEX_eq _ _ _ _ (by norm_num)]
    split_ifs with hc'
    · obtain ⟨w, hw⟩ := hc'
      exact hJ.2.1 (JQ_colorable I ∅ (fun _ => False) w hw (fun v hv => by simp at hv))
    · unfold coinFrac; positivity

end

end KColoringFaster.ListBootstrap.BS
end


