-- Prove2me | Definitions.hex_3d.hex_aa.Def_CMatch_OR
-- name    : CMatch_OR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:17:50.000048+00:00
-- url     : https://prove2.me/theorems/3daa9164-e44c-590f-97b5-ef8f6fdd0c86
-- title:
--   Catalytic matching: matrix entry oracles
-- statement:
--   L1 entry oracles for the evaluated (masked, perturbed, row/column-zeroed) Tutte matrix of the input graph with dummy vertices, and for the weighted Tutte matrix evaluated at $z = 2^\sigma$ with the modifications used by the threshold test; together with the bridge to the mathematical Tutte matrix. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF

section
namespace CatalyticMatching.Impl.Orx
open CatalyticMatching.Impl CatalyticMatching.General
theorem flatMap_getElem? {α β : Type*} (g : α → List β) (n : ℕ) (hg : ∀ a, (g a).length = n) :
    ∀ (l : List α) (i j : ℕ), j < n → (l.flatMap g)[i * n + j]? = (l[i]?).bind (fun a => (g a)[j]?)
  | [], i, j, _ => by simp
  | a :: l, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    rw [List.getElem?_append_left (by rw [hg]; exact hj)]
  | a :: l, i + 1, j, hj => by
    simp only [List.flatMap_cons, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [hg]; nlinarith), hg]
    have : (i + 1) * n + j - n = i * n + j := by rw [add_mul]; omega
    rw [this]
    exact flatMap_getElem? g n hg l i j hj
theorem vertexPairs_getElem? (n i j : ℕ) (hi : i < n) (hj : j < n) :
    (vertexPairs n)[i * n + j]? = some (⟨i, hi⟩, ⟨j, hj⟩) := by
  unfold vertexPairs
  rw [flatMap_getElem? _ n (by intro a; simp) _ i j hj]
  simp [hi, hj]
open Classical in
theorem inBit_graphBits {n : ℕ} (G : SimpleGraph (Fin n)) (i j : ℕ) (hi : i < n) (hj : j < n) :
    inBit (graphBits G) (n + 2 + i * n + j) = decide (G.Adj ⟨i, hi⟩ ⟨j, hj⟩) := by
  classical
  unfold inBit graphBits
  simp only [show n + 2 + i * n + j ≠ 0 by omega, if_false]
  rw [show n + 2 + i * n + j - 1 = (n + 1) + (i * n + j) by omega]
  rw [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_replicate, show n + 1 + (i * n + j) - n = 1 + (i * n + j) by omega]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_singleton, show 1 + (i * n + j) - 1 = i * n + j by omega]
  rw [List.getElem?_map, vertexPairs_getElem? n i j hi hj]
  simp
open Classical in
theorem adjX_graphBits {n : ℕ} (G : SimpleGraph (Fin n)) (d i j : ℕ) (hi : i < n + d) (hj : j < n + d) :
    adjX (graphBits G) n d i j = decide (dummyAdj G d ⟨i, hi⟩ ⟨j, hj⟩) := by
  unfold adjX dummyAdj
  by_cases h : i < n ∧ j < n
  · rw [if_pos h, inBit_graphBits G i j h.1 h.2]
    simp only [decide_eq_decide]
    constructor
    · intro ha; exact Or.inl ⟨h.1, h.2, ha⟩
    · rintro (⟨_, _, ha⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
      · exact ha
      · omega
      · omega
  · rw [if_neg h]
    simp only [decide_eq_decide]
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact Or.inr (Or.inl ⟨a, b⟩)
      · exact Or.inr (Or.inr ⟨a, c⟩)
    · rintro (⟨a, b, _⟩ | ⟨a, b⟩ | ⟨a, b⟩)
      · exact absurd ⟨a, b⟩ h
      · exact Or.inl ⟨a, b, hj⟩
      · exact Or.inr ⟨a, hi, b⟩
theorem keepM_minmax (cat : List Bool) (n2 : ℕ) (P : OPar) (i j : ℕ) :
    keepM cat n2 P (min i j) (max i j) = keepM cat n2 P i j := by
  unfold keepM
  rcases le_total i j with h | h
  · simp only [min_eq_left h, max_eq_right h]
  · simp only [min_eq_right h, max_eq_left h, min_eq_left h, max_eq_right h]
end CatalyticMatching.Impl.Orx
namespace CatalyticMatching.Impl
open CatalyticMatching.General
theorem mat_cast_apply {a b : ℕ} (h : a = b) (M : Matrix (Fin a) (Fin a) ℚ) (i j : Fin b) :
    (h ▸ M : Matrix (Fin b) (Fin b) ℚ) i j = M (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  subst h; rfl
open Classical in
theorem tutteZ_entry {n : ℕ} (G : SimpleGraph (Fin n)) (cat : List Bool) (P : OPar) (i j : ℕ)
    (hi : i < n + P.d) (hj : j < n + P.d) :
    ((tutteZ (graphBits G) cat n (gN2 n) P i j : ℤ) : ℚ) =
      if P.zf ≠ 0 ∧ (i = P.zu ∨ j = P.zu) then 0 else
        (if (kG G P.d (keepM cat (gN2 n) P)).Adj ⟨i, hi⟩ ⟨j, hj⟩ then
          (if i < j then (aV cat (gN2 n) P i j : ℚ) else -(aV cat (gN2 n) P j i : ℚ)) else 0) := by
  unfold tutteZ adjM
  rw [Orx.adjX_graphBits G P.d i j hi hj, ← Orx.keepM_minmax cat (gN2 n) P i j]
  by_cases hc : dummyAdj G P.d ⟨i, hi⟩ ⟨j, hj⟩ ∧
      keepM cat (gN2 n) P (min i j) (max i j) = true
  · rw [if_pos (show (kG G P.d (keepM cat (gN2 n) P)).Adj ⟨i, hi⟩ ⟨j, hj⟩ from hc)]
    have : (decide (dummyAdj G P.d ⟨i, hi⟩ ⟨j, hj⟩) && keepM cat (gN2 n) P (min i j) (max i j)) = true := by
      simp [hc.1, hc.2]
    simp only [this, if_true]
    split_ifs <;> push_cast <;> rfl
  · rw [if_neg (show ¬ (kG G P.d (keepM cat (gN2 n) P)).Adj ⟨i, hi⟩ ⟨j, hj⟩ from hc)]
    have : (decide (dummyAdj G P.d ⟨i, hi⟩ ⟨j, hj⟩) && keepM cat (gN2 n) P (min i j) (max i j)) = false := by
      simpa using hc
    simp only [this, Bool.false_eq_true, if_false]
    split_ifs <;> simp
theorem bridge1 : Bridge1 := by
  intro n G x cat P hN hx _hpe
  subst hx
  ext i j
  rw [mat_cast_apply]
  simp only [M1, matOf, Matrix.map_apply, Fin.val_cast]
  rw [tutteZ_entry G cat P i.val j.val i.isLt j.isLt]
  simp only [Fin.eta]
  by_cases hz : P.zf ≠ 0 ∧ P.zu < n + P.d
  · rw [dif_pos hz]
    simp only [zrc, tmat]
    by_cases hij : i = ⟨P.zu, hz.2⟩ ∨ j = ⟨P.zu, hz.2⟩
    · rw [if_pos hij, if_pos]
      refine ⟨hz.1, ?_⟩
      rcases hij with h | h
      · left; rw [h]
      · right; rw [h]
    · rw [if_neg hij, if_neg]
      · simp only [Fin.lt_def]
      · rintro ⟨_, h | h⟩
        · exact hij (Or.inl (Fin.ext h))
        · exact hij (Or.inr (Fin.ext h))
  · rw [dif_neg hz]
    simp only [tmat]
    rw [if_neg]
    · simp only [Fin.lt_def]
    · rintro ⟨h1, h | h⟩
      · exact hz ⟨h1, h ▸ i.isLt⟩
      · exact hz ⟨h1, h ▸ j.isLt⟩
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def lr (ob k : ℕ) : Reg := rg (ob + k)
abbrev lbs (ob : ℕ) : ℕ := ob + 16
def Step (x : List Bool) (w ob : ℕ) (mods : List Reg) (s s' : St NR) : Prop :=
  (∀ q, q ∉ mods → ¬ Scr (lbs ob) libScr q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧
    s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s'
theorem Step.reg {ob : ℕ} {mods : List Reg} {s s' : St NR} (h : Step x w ob mods s s') {q : Reg}
    (hq : q ∉ mods) (hq' : ¬ Scr (lbs ob) libScr q) : s'.reg q = s.reg q := h.1 q hq hq'
theorem Step.refl {ob : ℕ} {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) :
    Step x w ob [] s s := ⟨fun _ _ _ => rfl, rfl, rfl, hR, hH⟩
theorem Step.trans {ob : ℕ} {m₁ m₂ : List Reg} {s₁ s₂ s₃ : St NR} (h₁ : Step x w ob m₁ s₁ s₂)
    (h₂ : Step x w ob m₂ s₂ s₃) : Step x w ob (m₁ ++ m₂) s₁ s₃ := by
  refine ⟨fun q hq hq' => ?_, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2⟩
  simp only [List.mem_append, not_or] at hq
  rw [h₂.1 q hq.2 hq', h₁.1 q hq.1 hq']
theorem Step.mono {ob : ℕ} {m₁ m₂ : List Reg} {s s' : St NR} (h : Step x w ob m₁ s s')
    (hm : ∀ q ∈ m₁, q ∈ m₂) : Step x w ob m₂ s s' :=
  ⟨fun q hq hq' => h.1 q (fun h' => hq (hm q h')) hq', h.2⟩
theorem Step.regOK {ob : ℕ} {m : List Reg} {s s' : St NR} (h : Step x w ob m s s') : RegOK w s' :=
  h.2.2.2.1
theorem Step.heads {ob : ℕ} {m : List Reg} {s s' : St NR} (h : Step x w ob m s s') : HeadsOK x s' :=
  h.2.2.2.2
theorem Step.cat {ob : ℕ} {m : List Reg} {s s' : St NR} (h : Step x w ob m s s') : s'.cat = s.cat :=
  h.2.1
theorem Terminates.or_heads' {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) (hH : HeadsOK x s) :
    Terminates x w P s (fun s' => Q s' ∧ HeadsOK x s') B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, Exec.heads he hH.1 hH.2⟩, ht⟩
theorem lr_val {ob k : ℕ} (h : ob + k < NR) : (lr ob k).val = ob + k := rg_val h
theorem NR_eq : NR = 512 := rfl
theorem lr_ne {ob i j : ℕ} (hob : ob + 24 ≤ NR) (hi : i < 24) (hj : j < 24) (hij : i ≠ j) :
    lr ob i ≠ lr ob j := rg_ne hij (by rw [NR_eq] at *; omega) (by rw [NR_eq] at *; omega)
theorem lr_nlib {ob k : ℕ} (hob : ob + 24 ≤ NR) (hk : k < 16) : ¬ Scr (lbs ob) libScr (lr ob k) := by
  have h' : ob + k < NR := by rw [NR_eq] at *; omega
  unfold Scr; rw [lr_val h']; simp only [lbs, libScr]; omega
theorem lr_scr {ob k : ℕ} (hob : ob + 24 ≤ NR) (hk : k < 24) : Scr ob oScr (lr ob k) := by
  have h' : ob + k < NR := by rw [NR_eq] at *; omega
  unfold Scr; rw [lr_val h']; simp only [oScr]; omega
theorem rg_ne_lr {ob k j : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR) (hk : k < 64) (hj : j < 24) :
    rg k ≠ lr ob j := by
  have h1 : k < NR := by rw [NR_eq]; omega
  have h2 : ob + j < NR := by rw [NR_eq] at *; omega
  intro h; have := congrArg Fin.val h; rw [rg_val h1, lr_val h2] at this; omega
theorem rg_nlib {ob k : ℕ} (h64 : 64 ≤ ob) (hk : k < 64) : ¬ Scr (lbs ob) libScr (rg k) := by
  have h1 : k < NR := by rw [NR_eq]; omega
  unfold Scr; rw [rg_val h1]; simp only [lbs]; omega
theorem ext_ne_lr {ob j : ℕ} {q : Reg} (hob : ob + 24 ≤ NR) (hq : ¬ Scr ob oScr q) (hj : j < 24) :
    q ≠ lr ob j := by
  rintro rfl; exact hq (lr_scr hob hj)
theorem ext_nlib {ob : ℕ} {q : Reg} (hq : ¬ Scr ob oScr q) : ¬ Scr (lbs ob) libScr q := by
  unfold Scr at *; simp only [lbs, libScr, oScr] at *; omega
theorem step_setReg {ob : ℕ} {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (r : Reg) {v : ℕ}
    (hv : v < 2 ^ w) : Step x w ob [r] s (setReg s r v) := by
  refine ⟨fun q hq _ => ?_, rfl, rfl, hR.setReg hv, hH⟩
  exact setReg_reg_ne _ _ (by simpa using hq)
theorem t_mov {ob : ℕ} {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (r t : Reg) :
    Terminates x w (.op (.mov r t)) s (fun s' => s'.reg r = s.reg t ∧ Step x w ob [r] s s') 1 :=
  Terminates.op' ⟨by simp [Op.sem], step_setReg hR hH r (hR t)⟩
theorem t_clr {ob : ℕ} {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (r : Reg) :
    Terminates x w (.op (.clr r)) s (fun s' => s'.reg r = 0 ∧ Step x w ob [r] s s') 1 :=
  Terminates.op' ⟨by simp [Op.sem], step_setReg hR hH r (Nat.pos_of_ne_zero (by positivity))⟩
theorem t_add {ob : ℕ} {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (r t : Reg)
    (hv : s.reg r + s.reg t < 2 ^ w) :
    Terminates x w (.op (.add r t)) s
      (fun s' => s'.reg r = s.reg r + s.reg t ∧ Step x w ob [r] s s') 1 :=
  Terminates.op' ⟨by simp [Op.sem, Nat.mod_eq_of_lt hv], by
    simp only [Op.sem, Nat.mod_eq_of_lt hv]; exact step_setReg hR hH r hv⟩
theorem t_inc {ob : ℕ} {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (r : Reg)
    (hv : s.reg r + 1 < 2 ^ w) :
    Terminates x w (.op (.inc r)) s (fun s' => s'.reg r = s.reg r + 1 ∧ Step x w ob [r] s s') 1 :=
  Terminates.op' ⟨by simp [Op.sem, Nat.mod_eq_of_lt hv], by
    simp only [Op.sem, Nat.mod_eq_of_lt hv]; exact step_setReg hR hH r hv⟩
theorem t_skip {ob : ℕ} {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) {B : ℕ} :
    Terminates x w (.skip : Prog NR) s (fun s' => s' = s ∧ Step x w ob [] s s') B :=
  Terminates.skip ⟨rfl, Step.refl hR hH⟩
section lib
variable (L : LibOps) (hL : LibOK L)
include hL
theorem w_mul {ob : ℕ} (hob : ob + 24 ≤ NR) {r a b : Reg} (hr : ¬ Scr (lbs ob) libScr r)
    (ha : ¬ Scr (lbs ob) libScr a) (hb : ¬ Scr (lbs ob) libScr b) {s : St NR} (hR : RegOK w s)
    (hH : HeadsOK x s) (hfit : 2 * (s.reg a * s.reg b) < 2 ^ w) :
    Terminates x w (L.mul r a b (lbs ob)) s
      (fun s' => s'.reg r = s.reg a * s.reg b ∧ Step x w ob [r] s s') (20 * (w + 2)) := by
  refine ((hL.mul x w r a b (lbs ob) s (by simp only [lbs, libScr]; rw [NR_eq] at *; omega) hr ha hb hR hfit).or_heads' hH).mono ?_ le_rfl
  rintro s' ⟨⟨h1, hF, hR'⟩, hH'⟩
  refine ⟨h1, fun q hq hq' => hF.1 q ?_, hF.2.1, hF.2.2, hR', hH'⟩
  rintro (rfl | h); · simp at hq
  · exact hq' h
theorem w_setK {ob : ℕ} (hob : ob + 24 ≤ NR) {r : Reg} (hr : ¬ Scr (lbs ob) libScr r) (k : ℕ)
    {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (hk : k < 2 ^ w) :
    Terminates x w (L.setK r k (lbs ob)) s
      (fun s' => s'.reg r = k ∧ Step x w ob [r] s s') (10 * (Nat.log 2 k + 2)) := by
  refine ((hL.setK x w r k (lbs ob) s (by simp only [lbs, libScr]; rw [NR_eq] at *; omega) hr hR hk).or_heads' hH).mono ?_ le_rfl
  rintro s' ⟨⟨h1, hF, hR'⟩, hH'⟩
  refine ⟨h1, fun q hq hq' => hF.1 q ?_, hF.2.1, hF.2.2, hR', hH'⟩
  rintro (rfl | h); · simp at hq
  · exact hq' h
theorem w_readIn {ob : ℕ} (hob : ob + 24 ≤ NR) {d p : Reg} (hd : ¬ Scr (lbs ob) libScr d)
    (hp : ¬ Scr (lbs ob) libScr p) {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (hw : 1 ≤ w)
    (hpL : s.reg p ≤ x.length + 1) :
    Terminates x w (L.readIn d p (lbs ob)) s
      (fun s' => s'.reg d = (if inBit x (s.reg p) then 1 else 0) ∧ Step x w ob [d] s s')
      (10 * (s.ih + s.reg p + 2)) := by
  refine ((hL.readIn x w d p (lbs ob) s (by simp only [lbs, libScr]; rw [NR_eq] at *; omega) hd hp hR hw hH.1 hpL).or_heads' hH).mono ?_ le_rfl
  rintro s' ⟨⟨h1, hF, hR', _⟩, hH'⟩
  refine ⟨h1, fun q hq hq' => hF.1 q ?_, hF.2.1, hF.2.2, hR', hH'⟩
  rintro (rfl | h); · simp at hq
  · exact hq' h
theorem w_readBits {ob : ℕ} (hob : ob + 24 ≤ NR) {d a len : Reg} (hd : ¬ Scr (lbs ob) libScr d)
    (ha : ¬ Scr (lbs ob) libScr a) (hl : ¬ Scr (lbs ob) libScr len) {s : St NR} (hR : RegOK w s)
    (hH : HeadsOK x s) (hlw : s.reg len < w) (hal : s.reg a + s.reg len ≤ s.cat.length) :
    Terminates x w (L.readBits d a len (lbs ob)) s
      (fun s' => s'.reg d = bitsVal s.cat (s.reg a) (s.reg len) ∧ Step x w ob [d] s s')
      (10 * (s.ch + s.reg a + s.reg len + 2)) := by
  refine ((hL.readBits x w d a len (lbs ob) s (by simp only [lbs, libScr]; rw [NR_eq] at *; omega) hd ha hl hR hlw hH.2 hal).or_heads' hH).mono
    ?_ le_rfl
  rintro s' ⟨⟨h1, hF, hR', _⟩, hH'⟩
  refine ⟨h1, fun q hq hq' => hF.1 q ?_, hF.2.1, hF.2.2, hR', hH'⟩
  rintro (rfl | h); · simp at hq
  · exact hq' h
end lib
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
theorem lr_eq_iff {ob i j : ℕ} (hob : ob + 24 ≤ NR) (hi : i < 24) (hj : j < 24) :
    lr ob i = lr ob j ↔ i = j :=
  ⟨fun h => by
    have := congrArg Fin.val h
    rw [lr_val (by rw [NR_eq] at *; omega), lr_val (by rw [NR_eq] at *; omega)] at this; omega,
   fun h => h ▸ rfl⟩
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem T_chain {P : Prog NR} {ob : ℕ} {s s3 : St NR} {m1 m2 m : List Reg} {B : ℕ}
    (st : Step x w ob m1 s s3) (hm : ∀ q ∈ m1 ++ m2, q ∈ m) {Q : St NR → Prop}
    (h : Terminates x w P s3 (fun s' => Q s' ∧ Step x w ob m2 s3 s') B) :
    Terminates x w P s3 (fun s' => Q s' ∧ Step x w ob m s s') B :=
  h.mono (fun _ ⟨hq, st'⟩ => ⟨hq, (st.trans st').mono hm⟩) le_rfl
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem Step.ext {ob : ℕ} {m : List Reg} {s s' : St NR} (st : Step x w ob m s s')
    (hm : ∀ r ∈ m, Scr ob oScr r) {q : Reg} (hq : ¬ Scr ob oScr q) : s'.reg q = s.reg q :=
  st.reg (fun h => hq (hm q h)) (ext_nlib hq)
theorem or_low_nscr {ob : ℕ} (h64 : 64 ≤ ob) {q : Reg} (hq : q.val < 64) : ¬ Scr ob oScr q := by
  unfold Scr; omega
theorem Step.low {ob : ℕ} {m : List Reg} {s s' : St NR} (st : Step x w ob m s s')
    (hm : ∀ r ∈ m, Scr ob oScr r) (h64 : 64 ≤ ob) {q : Reg} (hq : q.val < 64) :
    s'.reg q = s.reg q := st.ext hm (or_low_nscr h64 hq)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
section
variable (L : LibOps)
open Prog in
def pqsB (ei ej : Reg) (ob : ℕ) : Prog NR :=
  ite (.lt ei ej) (seq (op (.mov (lr ob 4) ei)) (seq (op (.mov (lr ob 5) ej)) (op (.clr (lr ob 1)))))
    (seq (op (.mov (lr ob 4) ej)) (seq (op (.mov (lr ob 5) ei))
      (seq (op (.clr (lr ob 1))) (op (.inc (lr ob 1))))))
open Prog in
def adjB (ei ej : Reg) (ob : ℕ) : Prog NR :=
  seq (op (.mov (lr ob 8) RN)) (seq (op (.add (lr ob 8) RDd)) (seq (op (.clr (lr ob 3)))
    (ite (.lt ei RN)
      (ite (.lt ej RN)
        (seq (L.mul (lr ob 6) ei RN (lbs ob)) (seq (op (.add (lr ob 6) ej))
          (seq (op (.add (lr ob 6) RN)) (seq (op (.inc (lr ob 6))) (seq (op (.inc (lr ob 6)))
            (L.readIn (lr ob 3) (lr ob 6) (lbs ob)))))))
        (ite (.lt ej (lr ob 8)) (op (.inc (lr ob 3))) skip))
      (ite (.lt ei (lr ob 8)) (ite (.lt ej RN) (op (.inc (lr ob 3))) skip) skip))))
open Prog in
def maskB (ob : ℕ) : Prog NR :=
  ite (.zero (lr ob 3)) skip (ite (.zero RMf) skip
    (seq (L.mul (lr ob 6) (lr ob 4) RN2 (lbs ob)) (seq (op (.add (lr ob 6) (lr ob 5)))
      (seq (L.mul (lr ob 7) (lr ob 6) RMst (lbs ob)) (seq (op (.add (lr ob 7) RMb))
        (seq (L.setK (lr ob 9) 1 (lbs ob)) (L.readBits (lr ob 3) (lr ob 7) (lr ob 9) (lbs ob))))))))
open Prog in
def readV (ob : ℕ) : Prog NR :=
  seq (L.mul (lr ob 7) (lr ob 6) RSt (lbs ob)) (seq (op (.add (lr ob 7) RSb))
    (seq (L.readBits (lr ob 0) (lr ob 7) RSw (lbs ob)) (op (.add (lr ob 0) RSp))))
open Prog in
def valB (ob : ℕ) : Prog NR :=
  seq (L.mul (lr ob 6) (lr ob 4) RN2 (lbs ob)) (seq (op (.add (lr ob 6) (lr ob 5)))
    (ite (.zero RPe) (readV L ob) (ite (.lt (lr ob 6) RPi) (readV L ob)
      (ite (.lt RPi (lr ob 6)) (readV L ob) (op (.mov (lr ob 0) RPy))))))
open Prog in
def shB (ob : ℕ) : Prog NR :=
  seq (L.mul (lr ob 7) (lr ob 6) RWst (lbs ob)) (seq (op (.add (lr ob 7) RWb))
    (seq (L.readBits (lr ob 10) (lr ob 7) RWw (lbs ob)) (L.mul (lr ob 2) Rs (lr ob 10) (lbs ob))))
open Prog in
def core1 (ei ej : Reg) (ob : ℕ) : Prog NR :=
  seq (pqsB ei ej ob) (seq (adjB L ei ej ob) (seq (maskB L ob)
    (ite (.zero (lr ob 3)) skip (valB L ob))))
open Prog in
def core2 (ei ej : Reg) (ob : ℕ) : Prog NR :=
  seq (pqsB ei ej ob) (seq (adjB L ei ej ob) (seq (maskB L ob)
    (ite (.zero (lr ob 3)) skip (seq (valB L ob) (shB L ob)))))
open Prog in
def orPrelude (ob : ℕ) : Prog NR :=
  seq (op (.clr (lr ob 0))) (seq (op (.clr (lr ob 1))) (op (.clr (lr ob 2))))
open Prog in
def outB (osg omag osh : Reg) (ob : ℕ) : Prog NR :=
  seq (op (.mov osg (lr ob 1))) (seq (op (.mov omag (lr ob 0))) (op (.mov osh (lr ob 2))))
open Prog in
def unlessEq (a b : Reg) (c : Prog NR) : Prog NR :=
  ite (.lt a b) c (ite (.lt b a) c skip)
open Prog in
def zchk (ei ej : Reg) (ob : ℕ) : Prog NR :=
  ite (.zero RZf) (core1 L ei ej ob) (unlessEq ei RZu (unlessEq ej RZu (core1 L ei ej ob)))
def ent1 : EntCode := fun ei ej osg omag osh ob =>
  .seq (orPrelude ob) (.seq (zchk L ei ej ob) (outB osg omag osh ob))
open Prog in
def eqF (e a b : Reg) : Prog NR :=
  seq (op (.clr e)) (ite (.lt a b) skip (ite (.lt b a) skip (op (.inc e))))
open Prog in
def flagsB (ei ej : Reg) (ob : ℕ) : Prog NR :=
  seq (eqF (lr ob 12) ei RMi) (seq (eqF (lr ob 13) ej RMj)
    (seq (eqF (lr ob 14) ei RMj) (eqF (lr ob 15) ej RMi)))
open Prog in
def zB (ei ej : Reg) (ob : ℕ) : Prog NR :=
  seq (flagsB ei ej ob)
    (ite (.zero (lr ob 12))
      (ite (.zero (lr ob 14)) (core2 L ei ej ob) (ite (.zero (lr ob 15)) (core2 L ei ej ob) skip))
      (ite (.zero (lr ob 13))
        (ite (.zero (lr ob 14)) (core2 L ei ej ob) (ite (.zero (lr ob 15)) (core2 L ei ej ob) skip))
        skip))
open Prog in
def idB (ei ej : Reg) (ob : ℕ) : Prog NR :=
  ite (.lt ei ej) skip (ite (.lt ej ei) skip (op (.inc (lr ob 0))))
open Prog in
def iB (ei ej : Reg) (ob : ℕ) : Prog NR :=
  seq (flagsB ei ej ob)
    (ite (.zero (lr ob 12)) (ite (.zero (lr ob 13)) (ite (.zero (lr ob 14))
      (ite (.zero (lr ob 15)) (core2 L ei ej ob) (idB ei ej ob)) (idB ei ej ob)) (idB ei ej ob))
      (idB ei ej ob))
open Prog in
def mchk (ei ej : Reg) (ob : ℕ) : Prog NR :=
  ite (.zero RMd) (core2 L ei ej ob)
    (seq (L.setK (lr ob 11) 2 (lbs ob)) (ite (.lt RMd (lr ob 11)) (zB L ei ej ob) (iB L ei ej ob)))
def ent2 : EntCode := fun ei ej osg omag osh ob =>
  .seq (orPrelude ob) (.seq (mchk L ei ej ob) (outB osg omag osh ob))
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem bitsVal_one (cat : List Bool) (a : ℕ) :
    bitsVal cat a 1 = if cat.getD a false then 1 else 0 := by
  rw [bitsVal_succ, bitsVal_zero]; simp
theorem mask_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) {b : Bool} {p q n2 mf mb mst : ℕ}
    (hT : s.reg (lr ob 3) = if b then 1 else 0) (hp : s.reg (lr ob 4) = p)
    (hq : s.reg (lr ob 5) = q) (hn2 : s.reg RN2 = n2) (hmf : s.reg RMf = mf)
    (hmb : s.reg RMb = mb) (hmst : s.reg RMst = mst)
    (hidx : p * n2 + q ≤ s.cat.length) (hmask : mf ≠ 0 → mb + (p * n2 + q) * mst < s.cat.length)
    (hW : 4 * (s.cat.length + 2) < 2 ^ w) :
    Terminates x w (maskB L ob) s (fun s' =>
      s'.reg (lr ob 3) =
        (if (b && (decide (mf = 0) || s.cat.getD (mb + (p * n2 + q) * mst) false)) then 1 else 0) ∧
      Step x w ob [lr ob 3, lr ob 6, lr ob 7, lr ob 9] s s')
      (40 * (w + 2) + 20 * s.cat.length + 60) := by
  have nN2 : ¬ Scr (lbs ob) libScr RN2 := rg_nlib h64 (by norm_num)
  have nMst : ¬ Scr (lbs ob) libScr RMst := rg_nlib h64 (by norm_num)
  have nMb : ¬ Scr (lbs ob) libScr RMb := rg_nlib h64 (by norm_num)
  have rN2 : ∀ k, k < 24 → RN2 ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have rMst : ∀ k, k < 24 → RMst ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have rMb : ∀ k, k < 24 → RMb ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have l3 : ¬ Scr (lbs ob) libScr (lr ob 3) := lr_nlib hob (by norm_num)
  have l4 : ¬ Scr (lbs ob) libScr (lr ob 4) := lr_nlib hob (by norm_num)
  have l5 : ¬ Scr (lbs ob) libScr (lr ob 5) := lr_nlib hob (by norm_num)
  have l6 : ¬ Scr (lbs ob) libScr (lr ob 6) := lr_nlib hob (by norm_num)
  have l7 : ¬ Scr (lbs ob) libScr (lr ob 7) := lr_nlib hob (by norm_num)
  have l9 : ¬ Scr (lbs ob) libScr (lr ob 9) := lr_nlib hob (by norm_num)
  have hw2 : 2 < w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  apply Terminates.ite (B := 40 * (w + 2) + 20 * s.cat.length + 59)
  · intro hc
    simp only [Cond.eval, beq_iff_eq, hT] at hc
    have hb : b = false := by cases b <;> simp_all
    refine (t_skip (ob := ob) hR hH).mono (fun s' ⟨h1, h2⟩ => ⟨?_, h2.mono (by simp)⟩) le_rfl
    rw [h1, hT, hb]; rfl
  · intro hc
    simp only [Cond.eval, beq_iff_eq, hT] at hc
    have hb : b = true := by cases b <;> simp_all
    refine (Terminates.ite (B := 40 * (w + 2) + 20 * s.cat.length + 58) (fun hc2 => ?_)
      (fun hc2 => ?_)).mono (fun s h => h) le_rfl
    · simp only [Cond.eval, beq_iff_eq, hmf] at hc2
      refine (t_skip (ob := ob) hR hH).mono (fun s' ⟨h1, h2⟩ => ⟨?_, h2.mono (by simp)⟩) le_rfl
      have hc2' : mf = 0 := by simpa using hc2
      rw [h1, hT, hb]; simp [hc2']
    · simp only [Cond.eval, beq_iff_eq, hmf] at hc2
      have hc2' : mf ≠ 0 := by simpa using hc2
      have hm := hmask hc2'
      refine ((w_mul L hL hob l6 l4 nN2 hR hH ?_).seq fun s1 ⟨a1, st1⟩ =>
        ((t_add (ob := ob) st1.regOK st1.heads (lr ob 6) (lr ob 5) ?_).seq fun s2 ⟨a2, st2⟩ =>
        ((w_mul L hL hob l7 l6 nMst st2.regOK st2.heads ?_).seq fun s3 ⟨a3, st3⟩ =>
        ((t_add (ob := ob) st3.regOK st3.heads (lr ob 7) RMb ?_).seq fun s4 ⟨a4, st4⟩ =>
        ((w_setK L hL hob l9 1 st4.regOK st4.heads (by omega)).seq fun s5 ⟨a5, st5⟩ =>
        (w_readBits L hL hob l3 l7 l9 st5.regOK st5.heads ?_ ?_).mono
          (fun s6 ⟨a6, st6⟩ => ?_) (show _ ≤ 20 * s.cat.length + 30 from ?_)))))).mono
          (fun s h => h) (by rw [Nat.log_one_right]; omega)
      · rw [hp, hn2]; nlinarith
      · rw [a1, st1.reg (by simp [lr_eq_iff hob]) l5, hp, hn2, hq]; omega
      · rw [a2, a1, st1.reg (by simp [lr_eq_iff hob]) l5, hp, hn2, hq,
          (st1.trans st2).reg (by simp [rMst]) nMst, hmst]; nlinarith
      · rw [a3, a2, a1, st1.reg (by simp [lr_eq_iff hob]) l5, hp, hn2, hq,
          (st1.trans st2).reg (by simp [rMst]) nMst, hmst, ((st1.trans st2).trans st3).reg
          (by simp [rMb]) nMb, hmb]; omega
      · rw [a5]; omega
      · rw [a5, st5.reg (by simp [lr_eq_iff hob]) l7, a4, a3, a2, a1,
          st1.reg (by simp [lr_eq_iff hob]) l5, hp, hn2, hq,
          (st1.trans st2).reg (by simp [rMst]) nMst, hmst, ((st1.trans st2).trans st3).reg
          (by simp [rMb]) nMb, hmb, (((st1.trans st2).trans st3).trans st4).trans st5 |>.cat]; omega
      · have hB : s5.reg (lr ob 7) = (p * n2 + q) * mst + mb := by
          rw [st5.reg (by simp [lr_eq_iff hob]) l7, a4, a3, a2, a1,
            st1.reg (by simp [lr_eq_iff hob]) l5, hp, hn2, hq,
            (st1.trans st2).reg (by simp [rMst]) nMst, hmst, ((st1.trans st2).trans st3).reg
            (by simp [rMb]) nMb, hmb]
        have hc5 := (((st1.trans st2).trans st3).trans st4).trans st5 |>.cat
        have := st5.heads.2
        rw [hB, a5]; rw [hc5] at this; omega
      · refine ⟨?_, (((((st1.trans st2).trans st3).trans st4).trans st5).trans st6).mono (by simp)⟩
        have hB : s5.reg (lr ob 7) = (p * n2 + q) * mst + mb := by
          rw [st5.reg (by simp [lr_eq_iff hob]) l7, a4, a3, a2, a1,
            st1.reg (by simp [lr_eq_iff hob]) l5, hp, hn2, hq,
            (st1.trans st2).reg (by simp [rMst]) nMst, hmst, ((st1.trans st2).trans st3).reg
            (by simp [rMb]) nMb, hmb]
        have hc5 := (((st1.trans st2).trans st3).trans st4).trans st5 |>.cat
        rw [a6, hB, a5, hc5, bitsVal_one, hb, add_comm ((p * n2 + q) * mst) mb]
        simp [hc2']
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem readV_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) {e sb st sw sp : ℕ}
    (hA : s.reg (lr ob 6) = e) (hsb : s.reg RSb = sb) (hst : s.reg RSt = st)
    (hsw : s.reg RSw = sw) (hsp : s.reg RSp = sp)
    (hfield : sb + e * st + sw ≤ s.cat.length) (hswl : sw < w) (hv : 2 ^ sw + sp < 2 ^ w)
    (hW : 4 * (s.cat.length + 2) < 2 ^ w) :
    Terminates x w (readV L ob) s (fun s' =>
      s'.reg (lr ob 0) = bitsVal s.cat (sb + e * st) sw + sp ∧
      Step x w ob [lr ob 7, lr ob 0] s s') (20 * (w + 2) + 20 * s.cat.length + 25) := by
  have nSt : ¬ Scr (lbs ob) libScr RSt := rg_nlib h64 (by norm_num)
  have nSb : ¬ Scr (lbs ob) libScr RSb := rg_nlib h64 (by norm_num)
  have nSw : ¬ Scr (lbs ob) libScr RSw := rg_nlib h64 (by norm_num)
  have nSp : ¬ Scr (lbs ob) libScr RSp := rg_nlib h64 (by norm_num)
  have rSb : ∀ k, k < 24 → RSb ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have rSw : ∀ k, k < 24 → RSw ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have rSp : ∀ k, k < 24 → RSp ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have l0 : ¬ Scr (lbs ob) libScr (lr ob 0) := lr_nlib hob (by norm_num)
  have l6 : ¬ Scr (lbs ob) libScr (lr ob 6) := lr_nlib hob (by norm_num)
  have l7 : ¬ Scr (lbs ob) libScr (lr ob 7) := lr_nlib hob (by norm_num)
  have hbits := bitsVal_lt s.cat sw (sb + e * st)
  refine ((w_mul L hL hob l7 l6 nSt hR hH ?_).seq fun s1 ⟨a1, st1⟩ =>
    ((t_add (ob := ob) st1.regOK st1.heads (lr ob 7) RSb ?_).seq fun s2 ⟨a2, st2⟩ =>
    (((w_readBits L hL hob l0 l7 nSw st2.regOK st2.heads ?_ ?_).mono (fun s h => h)
      (show _ ≤ 20 * s.cat.length + 23 from ?_)).seq fun s3 ⟨a3, st3⟩ =>
    (t_add (ob := ob) st3.regOK st3.heads (lr ob 0) RSp ?_).mono
      (fun s4 ⟨a4, st4⟩ => ?_) le_rfl))).mono
      (fun s h => h) (by omega)
  · rw [hA, hst]; nlinarith
  · rw [a1, hA, hst, st1.reg (by simp [rSb]) nSb, hsb]; omega
  · rw [(st1.trans st2).reg (by simp [rSw]) nSw, hsw]; exact hswl
  · rw [(st1.trans st2).reg (by simp [rSw]) nSw, hsw, a2, a1, hA, hst,
      st1.reg (by simp [rSb]) nSb, hsb, (st1.trans st2).cat]; omega
  · have := st2.heads.2
    rw [(st1.trans st2).reg (by simp [rSw]) nSw, hsw, a2, a1, hA, hst,
      st1.reg (by simp [rSb]) nSb, hsb]
    rw [(st1.trans st2).cat] at this; omega
  · rw [a3, (st1.trans st2).reg (by simp [rSw]) nSw, hsw, a2, a1, hA, hst,
      st1.reg (by simp [rSb]) nSb, hsb, (st1.trans st2).cat,
      ((st1.trans st2).trans st3).reg (by simp [rSp]) nSp, hsp, add_comm (e * st) sb]; omega
  · refine ⟨?_, (((st1.trans st2).trans st3).trans st4).mono (by simp)⟩
    rw [a4, a3, (st1.trans st2).reg (by simp [rSw]) nSw, hsw, a2, a1, hA, hst,
      st1.reg (by simp [rSb]) nSb, hsb, (st1.trans st2).cat,
      ((st1.trans st2).trans st3).reg (by simp [rSp]) nSp, hsp, add_comm (e * st) sb]
theorem val_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) {p q n2 pe pi py sb st sw sp : ℕ}
    (hp : s.reg (lr ob 4) = p) (hq : s.reg (lr ob 5) = q) (hn2 : s.reg RN2 = n2)
    (hpe : s.reg RPe = pe) (hpi : s.reg RPi = pi) (hpy : s.reg RPy = py)
    (hsb : s.reg RSb = sb) (hst : s.reg RSt = st) (hsw : s.reg RSw = sw) (hsp : s.reg RSp = sp)
    (hidx : p * n2 + q ≤ s.cat.length)
    (hfield : sb + (p * n2 + q) * st + sw ≤ s.cat.length) (hswl : sw < w)
    (hv : 2 ^ sw + sp < 2 ^ w) (hW : 4 * (s.cat.length + 2) < 2 ^ w) :
    Terminates x w (valB L ob) s (fun s' =>
      s'.reg (lr ob 6) = p * n2 + q ∧
      s'.reg (lr ob 0) = (if pe ≠ 0 ∧ p * n2 + q = pi then py else
        bitsVal s.cat (sb + (p * n2 + q) * st) sw + sp) ∧
      Step x w ob [lr ob 6, lr ob 7, lr ob 0] s s') (40 * (w + 2) + 20 * s.cat.length + 40) := by
  have nN2 : ¬ Scr (lbs ob) libScr RN2 := rg_nlib h64 (by norm_num)
  have l4 : ¬ Scr (lbs ob) libScr (lr ob 4) := lr_nlib hob (by norm_num)
  have l5 : ¬ Scr (lbs ob) libScr (lr ob 5) := lr_nlib hob (by norm_num)
  have l6 : ¬ Scr (lbs ob) libScr (lr ob 6) := lr_nlib hob (by norm_num)
  have l0 : ¬ Scr (lbs ob) libScr (lr ob 0) := lr_nlib hob (by norm_num)
  have rs : ∀ (q : Reg), q.val < 64 → ¬ Scr (lbs ob) libScr q ∧ ∀ k, k < 24 → q ≠ lr ob k :=
    fun q hq => ⟨by have := rg_nlib (ob := ob) h64 hq; rwa [show rg q.val = q from Fin.ext
      (rg_val (by omega))] at this, fun k hk => by
      have := rg_ne_lr h64 hob hq hk; rwa [show rg q.val = q from Fin.ext (rg_val (by omega))] at this⟩
  have kPe := rs RPe (by decide)
  have kPi := rs RPi (by decide)
  have kPy := rs RPy (by decide)
  have kSb := rs RSb (by decide)
  have kSt := rs RSt (by decide)
  have kSw := rs RSw (by decide)
  have kSp := rs RSp (by decide)
  refine ((w_mul L hL hob l6 l4 nN2 hR hH ?_).seq fun s1 ⟨a1, st1⟩ =>
    ((t_add (ob := ob) st1.regOK st1.heads (lr ob 6) (lr ob 5) ?_).seq fun s2 ⟨a2, st2⟩ => ?_)).mono
      (fun s h => h) (show 20 * (w + 2) + (1 + (20 * (w + 2) + 20 * s.cat.length + 28)) ≤ _ by omega)
  · rw [hp, hn2]; nlinarith
  · rw [a1, st1.reg (by simp [lr_eq_iff hob]) l5, hp, hn2, hq]; omega
  have st12 := st1.trans st2
  have vA : s2.reg (lr ob 6) = p * n2 + q := by
    rw [a2, a1, st1.reg (by simp [lr_eq_iff hob]) l5, hp, hn2, hq]
  have vr : ∀ (r : Reg), r.val < 64 → s2.reg r = s.reg r := fun r hr =>
    st12.reg (by have := (rs r hr).2; simp [this]) (rs r hr).1
  have hcat : s2.cat = s.cat := st12.cat
  have RV := readV_spec L hL h64 hob st12.regOK st12.heads (e := p * n2 + q) vA
    (by rw [vr RSb (by decide), hsb]) (by rw [vr RSt (by decide), hst])
    (by rw [vr RSw (by decide), hsw]) (by rw [vr RSp (by decide), hsp]) (by rw [hcat]; exact hfield)
    hswl hv (by rw [hcat]; exact hW)
  have hRV : ¬ (pe ≠ 0 ∧ p * n2 + q = pi) → Terminates x w (readV L ob) s2 (fun s' =>
      s'.reg (lr ob 6) = p * n2 + q ∧
      s'.reg (lr ob 0) = (if pe ≠ 0 ∧ p * n2 + q = pi then py else
        bitsVal s.cat (sb + (p * n2 + q) * st) sw + sp) ∧
      Step x w ob [lr ob 6, lr ob 7, lr ob 0] s s') (20 * (w + 2) + 20 * s.cat.length + 25) := by
    intro hne
    refine RV.mono (fun s' ⟨h1, h2⟩ => ⟨?_, ?_, (st12.trans h2).mono (by simp)⟩) (by rw [hcat])
    · rw [h2.reg (by simp [lr_eq_iff hob]) l6, vA]
    · rw [h1, hcat, if_neg hne]
  have hMV : (pe ≠ 0 ∧ p * n2 + q = pi) → Terminates x w (.op (.mov (lr ob 0) RPy)) s2 (fun s' =>
      s'.reg (lr ob 6) = p * n2 + q ∧
      s'.reg (lr ob 0) = (if pe ≠ 0 ∧ p * n2 + q = pi then py else
        bitsVal s.cat (sb + (p * n2 + q) * st) sw + sp) ∧
      Step x w ob [lr ob 6, lr ob 7, lr ob 0] s s') 1 := by
    intro heq
    refine (t_mov (ob := ob) st12.regOK st12.heads (lr ob 0) RPy).mono
      (fun s' ⟨h1, h2⟩ => ⟨?_, ?_, (st12.trans h2).mono (by simp)⟩) le_rfl
    · rw [h2.reg (by simp [lr_eq_iff hob]) l6, vA]
    · rw [h1, if_pos heq, vr RPy (by decide), hpy]
  have vPe : s2.reg RPe = pe := by rw [vr RPe (by decide), hpe]
  have vPi : s2.reg RPi = pi := by rw [vr RPi (by decide), hpi]
  apply Terminates.ite (B := 20 * (w + 2) + 20 * s.cat.length + 27)
  · intro hc
    simp only [Cond.eval, beq_iff_eq, vPe] at hc
    exact (hRV (by omega)).mono (fun s h => h) (by omega)
  · intro hc
    simp only [Cond.eval, beq_iff_eq, vPe] at hc
    have hpe0 : pe ≠ 0 := by simpa using hc
    refine (Terminates.ite (B := 20 * (w + 2) + 20 * s.cat.length + 26) (fun hc2 => ?_)
      (fun hc2 => ?_)).mono (fun s h => h) le_rfl
    · simp only [Cond.eval, decide_eq_true_eq, vA, vPi] at hc2
      exact (hRV (by omega)).mono (fun s h => h) (by omega)
    · simp only [Cond.eval, decide_eq_false_iff_not, vA, vPi, not_lt] at hc2
      refine (Terminates.ite (B := 20 * (w + 2) + 20 * s.cat.length + 25) (fun hc3 => ?_)
        (fun hc3 => ?_)).mono (fun s h => h) le_rfl
      · simp only [Cond.eval, decide_eq_true_eq, vA, vPi] at hc3
        exact (hRV (by omega)).mono (fun s h => h) (by omega)
      · simp only [Cond.eval, decide_eq_false_iff_not, vA, vPi, not_lt] at hc3
        exact (hMV ⟨hpe0, by omega⟩).mono (fun s h => h) (by omega)
theorem sh_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) {e wb wst ww σ : ℕ}
    (hA : s.reg (lr ob 6) = e) (hwb : s.reg RWb = wb) (hwst : s.reg RWst = wst)
    (hww : s.reg RWw = ww) (hσ : s.reg Rs = σ)
    (hfield : wb + e * wst + ww ≤ s.cat.length) (hwwl : ww < w) (hv : 2 * (σ * 2 ^ ww) < 2 ^ w)
    (hW : 4 * (s.cat.length + 2) < 2 ^ w) :
    Terminates x w (shB L ob) s (fun s' =>
      s'.reg (lr ob 2) = σ * bitsVal s.cat (wb + e * wst) ww ∧
      Step x w ob [lr ob 7, lr ob 10, lr ob 2] s s') (40 * (w + 2) + 20 * s.cat.length + 25) := by
  have nWst : ¬ Scr (lbs ob) libScr RWst := rg_nlib h64 (by norm_num)
  have nWb : ¬ Scr (lbs ob) libScr RWb := rg_nlib h64 (by norm_num)
  have nWw : ¬ Scr (lbs ob) libScr RWw := rg_nlib h64 (by norm_num)
  have nS : ¬ Scr (lbs ob) libScr Rs := rg_nlib h64 (by norm_num)
  have rWb : ∀ k, k < 24 → RWb ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have rWw : ∀ k, k < 24 → RWw ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have rS : ∀ k, k < 24 → Rs ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have l2 : ¬ Scr (lbs ob) libScr (lr ob 2) := lr_nlib hob (by norm_num)
  have l6 : ¬ Scr (lbs ob) libScr (lr ob 6) := lr_nlib hob (by norm_num)
  have l7 : ¬ Scr (lbs ob) libScr (lr ob 7) := lr_nlib hob (by norm_num)
  have l10 : ¬ Scr (lbs ob) libScr (lr ob 10) := lr_nlib hob (by norm_num)
  have hbits := bitsVal_lt s.cat ww (wb + e * wst)
  refine ((w_mul L hL hob l7 l6 nWst hR hH ?_).seq fun s1 ⟨a1, st1⟩ =>
    ((t_add (ob := ob) st1.regOK st1.heads (lr ob 7) RWb ?_).seq fun s2 ⟨a2, st2⟩ =>
    (((w_readBits L hL hob l10 l7 nWw st2.regOK st2.heads ?_ ?_).mono (fun s h => h)
      (show _ ≤ 20 * s.cat.length + 23 from ?_)).seq fun s3 ⟨a3, st3⟩ =>
    (w_mul L hL hob l2 nS l10 st3.regOK st3.heads ?_).mono
      (fun s4 ⟨a4, st4⟩ => ?_) le_rfl))).mono
      (fun s h => h) (by omega)
  · rw [hA, hwst]; nlinarith
  · rw [a1, hA, hwst, st1.reg (by simp [rWb]) nWb, hwb]; omega
  · rw [(st1.trans st2).reg (by simp [rWw]) nWw, hww]; exact hwwl
  · rw [(st1.trans st2).reg (by simp [rWw]) nWw, hww, a2, a1, hA, hwst,
      st1.reg (by simp [rWb]) nWb, hwb, (st1.trans st2).cat]; omega
  · have := st2.heads.2
    rw [(st1.trans st2).reg (by simp [rWw]) nWw, hww, a2, a1, hA, hwst,
      st1.reg (by simp [rWb]) nWb, hwb]
    rw [(st1.trans st2).cat] at this; omega
  · rw [a3, (st1.trans st2).reg (by simp [rWw]) nWw, hww, a2, a1, hA, hwst,
      st1.reg (by simp [rWb]) nWb, hwb, (st1.trans st2).cat,
      ((st1.trans st2).trans st3).reg (by simp [rS]) nS, hσ]
    have : σ * bitsVal s.cat (e * wst + wb) ww ≤ σ * 2 ^ ww := by
      have := bitsVal_lt s.cat ww (e * wst + wb); exact Nat.mul_le_mul_left _ this.le
    omega
  · refine ⟨?_, (((st1.trans st2).trans st3).trans st4).mono (by simp)⟩
    rw [a4, a3, (st1.trans st2).reg (by simp [rWw]) nWw, hww, a2, a1, hA, hwst,
      st1.reg (by simp [rWb]) nWb, hwb, (st1.trans st2).cat,
      ((st1.trans st2).trans st3).reg (by simp [rS]) nS, hσ, add_comm (e * wst) wb]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
theorem wide_facts {n C w : ℕ} (h : WideOK n C w) :
    4 * (C + 2) < 2 ^ w ∧ 2 ^ gB n + 2 < 2 ^ w ∧ 2 * gK n < 2 ^ w ∧ gB n < w := by
  unfold WideOK at h
  have h2b : 0 < 2 ^ gB n := Nat.pos_of_ne_zero (by positivity)
  generalize hY : 2 ^ gB n + C + gK n + 16 = Y at h
  have hY16 : 16 ≤ Y := by omega
  have h7 : 4 ≤ Y ^ 7 := by
    calc 4 ≤ 16 := by norm_num
      _ ≤ Y := hY16
      _ ≤ Y ^ 7 := Nat.le_self_pow (by norm_num) Y
  have hY8 : 4 * Y ≤ Y ^ 8 := by
    rw [pow_succ]; nlinarith
  have h1 : 4 * Y < 2 ^ w := lt_of_le_of_lt hY8 h
  refine ⟨by omega, by omega, by omega, ?_⟩
  have : 2 ^ gB n < 2 ^ w := by omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
theorem gS_eq (n : ℕ) : gS n = (2 * n) * (2 * n) := rfl
theorem gS_le_gEB (n : ℕ) : gS n ≤ gEB n := by
  unfold gEB gBS gB
  have h1 : 1 ≤ gLg n := by unfold gLg; omega
  rcases Nat.eq_zero_or_pos (gS n) with h | h
  · rw [h]; simp
  · have : gS n ≤ gS n * (gS n * (8 * gLg n)) := by
      apply Nat.le_mul_of_pos_right; positivity
    omega
theorem gEB_le_C {x : List Bool} {w n : ℕ} {s : St NR} (h : StdPre x w n s) :
    gEB n ≤ s.cat.length := by
  have := h.2.2.2.2.2.1; unfold gU at this; omega
theorem L_le_C {x : List Bool} {w n : ℕ} {s : St NR} (h : StdPre x w n s) :
    x.length ≤ s.cat.length := by
  have h1 := gEB_le_C h
  have h2 := gS_le_gEB n
  rw [h.2.1, gS_eq] at *
  have := h.1
  nlinarith
theorem idx_lt {n d p q : ℕ} (hd : d ≤ n) (hp : p < n + d) (hq : q < n + d) :
    p * gN2 n + q < gS n := by
  unfold gS gN2
  have hp' : p + 1 ≤ 2 * n := by omega
  nlinarith
theorem sigma_bound {n : ℕ} (hn : 1 ≤ n) : gs n * 2 ^ gB n ≤ gK n := by
  unfold gK
  have : gs n * 2 ^ gB n ≤ gs n * (gN2 n * 2 ^ gB n + 1) := by
    apply Nat.mul_le_mul_left
    have : 1 ≤ gN2 n := by unfold gN2; omega
    nlinarith [Nat.one_le_two_pow (n := gB n)]
  omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem pqs_spec {ob : ℕ} (hob : ob + 24 ≤ NR) {ei ej : Reg} (hei : ¬ Scr ob oScr ei)
    (hej : ¬ Scr ob oScr ej) {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (hw : 1 < 2 ^ w) :
    Terminates x w (pqsB ei ej ob) s (fun s' =>
      s'.reg (lr ob 4) = (if s.reg ei < s.reg ej then s.reg ei else s.reg ej) ∧
      s'.reg (lr ob 5) = (if s.reg ei < s.reg ej then s.reg ej else s.reg ei) ∧
      s'.reg (lr ob 1) = (if s.reg ei < s.reg ej then 0 else 1) ∧
      Step x w ob [lr ob 4, lr ob 5, lr ob 1] s s') 5 := by
  have e1 : ∀ j, j < 24 → ei ≠ lr ob j := fun j hj => ext_ne_lr hob hei hj
  have e2 : ∀ j, j < 24 → ej ≠ lr ob j := fun j hj => ext_ne_lr hob hej hj
  have n1 := ext_nlib hei; have n2 := ext_nlib hej
  have l4 : ¬ Scr (lbs ob) libScr (lr ob 4) := lr_nlib hob (by norm_num)
  have l5 : ¬ Scr (lbs ob) libScr (lr ob 5) := lr_nlib hob (by norm_num)
  have l1 : ¬ Scr (lbs ob) libScr (lr ob 1) := lr_nlib hob (by norm_num)
  apply Terminates.ite
  · intro hc
    simp only [Cond.eval, decide_eq_true_eq] at hc
    refine ((t_mov (ob := ob) hR hH (lr ob 4) ei).seq fun s1 ⟨a1, st1⟩ =>
      ((t_mov (ob := ob) st1.regOK st1.heads (lr ob 5) ej).seq fun s2 ⟨a2, st2⟩ =>
        (t_clr (ob := ob) st2.regOK st2.heads (lr ob 1)).mono (fun s3 ⟨a3, st3⟩ => ?_) le_rfl)).mono
      (fun s h => h) (by norm_num)
    have st := (st1.trans st2).trans st3
    refine ⟨?_, ?_, ?_, st.mono (by simp)⟩
    · rw [st3.reg (by simp [lr_eq_iff hob]) l4, st2.reg (by simp [lr_eq_iff hob]) l4, a1]; simp [hc]
    · rw [st3.reg (by simp [lr_eq_iff hob]) l5, a2, st1.reg (by simp [e2]) n2]; simp [hc]
    · rw [a3]; simp [hc]
  · intro hc
    simp only [Cond.eval, decide_eq_false_iff_not] at hc
    refine ((t_mov (ob := ob) hR hH (lr ob 4) ej).seq fun s1 ⟨a1, st1⟩ =>
      ((t_mov (ob := ob) st1.regOK st1.heads (lr ob 5) ei).seq fun s2 ⟨a2, st2⟩ =>
        ((t_clr (ob := ob) st2.regOK st2.heads (lr ob 1)).seq fun s3 ⟨a3, st3⟩ =>
          (t_inc (ob := ob) st3.regOK st3.heads (lr ob 1) (by rw [a3]; omega)).mono
            (fun s4 ⟨a4, st4⟩ => ?_) le_rfl))).mono (fun s h => h) (by norm_num)
    have st := ((st1.trans st2).trans st3).trans st4
    refine ⟨?_, ?_, ?_, st.mono (by simp)⟩
    · rw [st4.reg (by simp [lr_eq_iff hob]) l4, st3.reg (by simp [lr_eq_iff hob]) l4,
        st2.reg (by simp [lr_eq_iff hob]) l4, a1]; simp [hc]
    · rw [st4.reg (by simp [lr_eq_iff hob]) l5, st3.reg (by simp [lr_eq_iff hob]) l5, a2,
        st1.reg (by simp [e1]) n1]; simp [hc]
    · rw [a4, a3]; simp [hc]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem adj_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {ei ej : Reg} (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s : St NR} (hR : RegOK w s)
    (hH : HeadsOK x s) {n d : ℕ} (hn : s.reg RN = n) (hd : s.reg RDd = d)
    (hi : s.reg ei < n + d) (hj : s.reg ej < n + d) (hdn : d ≤ n)
    (hLx : x.length = n + 1 + n * n) (hW : 4 * (x.length + 2) < 2 ^ w) :
    Terminates x w (adjB L ei ej ob) s (fun s' =>
      s'.reg (lr ob 3) = (if adjX x n d (s.reg ei) (s.reg ej) then 1 else 0) ∧
      Step x w ob [lr ob 8, lr ob 3, lr ob 6] s s') (20 * (w + 2) + 20 * x.length + 100) := by
  have e1 : ∀ k, k < 24 → ei ≠ lr ob k := fun k hk => ext_ne_lr hob hei hk
  have e2 : ∀ k, k < 24 → ej ≠ lr ob k := fun k hk => ext_ne_lr hob hej hk
  have n1 := ext_nlib hei
  have n2 := ext_nlib hej
  have rN : ∀ k, k < 24 → RN ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have rD : ∀ k, k < 24 → RDd ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have nN : ¬ Scr (lbs ob) libScr RN := rg_nlib h64 (by norm_num)
  have nD : ¬ Scr (lbs ob) libScr RDd := rg_nlib h64 (by norm_num)
  have l8 : ¬ Scr (lbs ob) libScr (lr ob 8) := lr_nlib hob (by norm_num)
  have l3 : ¬ Scr (lbs ob) libScr (lr ob 3) := lr_nlib hob (by norm_num)
  have l6 : ¬ Scr (lbs ob) libScr (lr ob 6) := lr_nlib hob (by norm_num)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp at hW
    · exact h
  have hnn : n ≤ x.length := by rw [hLx]; nlinarith
  refine ((t_mov (ob := ob) hR hH (lr ob 8) RN).seq fun s1 ⟨a1, st1⟩ =>
    ((t_add (ob := ob) st1.regOK st1.heads (lr ob 8) RDd ?_).seq fun s2 ⟨a2, st2⟩ =>
    ((t_clr (ob := ob) st2.regOK st2.heads (lr ob 3)).seq fun s3 ⟨a3, st3⟩ => ?_))).mono
      (fun s h => h) (show 1 + (1 + (1 + (20 * (w + 2) + 20 * x.length + 96))) ≤ _ by omega)
  · rw [a1, st1.reg (by simp [rD]) nD, hn, hd]; omega
  have st := (st1.trans st2).trans st3
  have v_ei : s3.reg ei = s.reg ei := st.reg (by simp [e1]) n1
  have v_ej : s3.reg ej = s.reg ej := st.reg (by simp [e2]) n2
  have v_N : s3.reg RN = n := by rw [st.reg (by simp [rN]) nN, hn]
  have v_8 : s3.reg (lr ob 8) = n + d := by
    rw [st3.reg (by simp [lr_eq_iff hob]) l8, a2, a1, st1.reg (by simp [rD]) nD, hn, hd]
  refine T_chain (m2 := [lr ob 3, lr ob 6]) st (by simp) ?_
  have hT : ∀ (b : Bool) (s' : St NR), s'.reg (lr ob 3) = (if b then 1 else 0) →
      adjX x n d (s.reg ei) (s.reg ej) = b →
      s'.reg (lr ob 3) = (if adjX x n d (s.reg ei) (s.reg ej) then 1 else 0) := by
    intro b s' h1 h2; rw [h2]; exact h1
  apply Terminates.ite
  · intro hc
    simp only [Cond.eval, decide_eq_true_eq, v_ei, v_N] at hc
    refine (Terminates.ite (B := 20 * (w + 2) + 20 * x.length + 94) (fun hc2 => ?_)
      (fun hc2 => ?_)).mono (fun s h => h) (by omega)
    · 
      simp only [Cond.eval, decide_eq_true_eq, v_ej, v_N] at hc2
      have hpos : s.reg ei * n + s.reg ej + n + 2 ≤ x.length := by
        rw [hLx]; nlinarith
      refine ((w_mul L hL hob l6 n1 nN st.regOK st.heads ?_).seq fun s4 ⟨a4, st4⟩ =>
        ((t_add (ob := ob) st4.regOK st4.heads (lr ob 6) ej ?_).seq fun s5 ⟨a5, st5⟩ =>
        ((t_add (ob := ob) st5.regOK st5.heads (lr ob 6) RN ?_).seq fun s6 ⟨a6, st6⟩ =>
        ((t_inc (ob := ob) st6.regOK st6.heads (lr ob 6) ?_).seq fun s7 ⟨a7, st7⟩ =>
        ((t_inc (ob := ob) st7.regOK st7.heads (lr ob 6) ?_).seq fun s8 ⟨a8, st8⟩ =>
        (w_readIn L hL hob l3 l6 st8.regOK st8.heads hw1 ?_).mono
          (fun s9 ⟨a9, st9⟩ => ?_) (show _ ≤ 10 * (2 * x.length + 3) from ?_)))))).mono
          (fun s h => h) (by omega)
      · rw [v_ei, v_N]; nlinarith
      · rw [a4, st4.reg (by simp [e2]) n2, v_ei, v_ej, v_N]; omega
      · rw [a5, st5.reg (by simp [rN]) nN, st4.reg (by simp [rN]) nN, a4, st4.reg (by simp [e2]) n2,
          v_ei, v_ej, v_N]; omega
      · rw [a6, a5, st5.reg (by simp [rN]) nN, st4.reg (by simp [rN]) nN, a4,
          st4.reg (by simp [e2]) n2, v_ei, v_ej, v_N]; omega
      · rw [a7, a6, a5, st5.reg (by simp [rN]) nN, st4.reg (by simp [rN]) nN, a4,
          st4.reg (by simp [e2]) n2, v_ei, v_ej, v_N]; omega
      · rw [a8, a7, a6, a5, st5.reg (by simp [rN]) nN, st4.reg (by simp [rN]) nN, a4,
          st4.reg (by simp [e2]) n2, v_ei, v_ej, v_N]; omega
      · have hA : s8.reg (lr ob 6) = n + 2 + s.reg ei * n + s.reg ej := by
          rw [a8, a7, a6, a5, st5.reg (by simp [rN]) nN, st4.reg (by simp [rN]) nN, a4,
            st4.reg (by simp [e2]) n2, v_ei, v_ej, v_N]; ring
        have := st8.heads.1
        rw [hA]; omega
      · have hA : s8.reg (lr ob 6) = n + 2 + s.reg ei * n + s.reg ej := by
          rw [a8, a7, a6, a5, st5.reg (by simp [rN]) nN, st4.reg (by simp [rN]) nN, a4,
            st4.reg (by simp [e2]) n2, v_ei, v_ej, v_N]; ring
        refine ⟨?_, ((((st4.trans st5).trans st6).trans st7).trans st8).trans st9 |>.mono (by simp)⟩
        rw [a9, hA]
        unfold adjX
        rw [if_pos (show s.reg ei < n ∧ s.reg ej < n from ⟨hc, hc2⟩)]
    · simp only [Cond.eval, decide_eq_false_iff_not, v_ej, v_N, not_lt] at hc2
      refine (Terminates.ite (B := 1) (fun hc3 => ?_) (fun hc3 => ?_)).mono (fun s h => h) (by omega)
      · simp only [Cond.eval, decide_eq_true_eq, v_ej, v_8] at hc3
        refine (t_inc (ob := ob) st.regOK st.heads (lr ob 3) (by rw [a3]; omega)).mono
          (fun s4 ⟨a4, st4⟩ => ⟨hT true s4 (by rw [a4, a3]; rfl) ?_, st4.mono (by simp)⟩) le_rfl
        unfold adjX; rw [if_neg (by omega)]; simp; omega
      · simp only [Cond.eval, decide_eq_false_iff_not, v_ej, v_8, not_lt] at hc3
        refine (t_skip (ob := ob) st.regOK st.heads).mono
          (fun s4 ⟨a4, st4⟩ => ⟨hT false s4 (by rw [a4, a3]; rfl) ?_, st4.mono (by simp)⟩) le_rfl
        unfold adjX; rw [if_neg (by omega)]; simp; omega
  · intro hc
    simp only [Cond.eval, decide_eq_false_iff_not, v_ei, v_N, not_lt] at hc
    refine (Terminates.ite (B := 3) (fun hc3 => ?_) (fun hc3 => ?_)).mono (fun s h => h) (by omega)
    · simp only [Cond.eval, decide_eq_true_eq, v_ei, v_8] at hc3
      refine (Terminates.ite (B := 1) (fun hc4 => ?_) (fun hc4 => ?_)).mono (fun s h => h) (by omega)
      · simp only [Cond.eval, decide_eq_true_eq, v_ej, v_N] at hc4
        refine (t_inc (ob := ob) st.regOK st.heads (lr ob 3) (by rw [a3]; omega)).mono
          (fun s4 ⟨a4, st4⟩ => ⟨hT true s4 (by rw [a4, a3]; rfl) ?_, st4.mono (by simp)⟩) le_rfl
        unfold adjX; rw [if_neg (by omega)]; simp; omega
      · simp only [Cond.eval, decide_eq_false_iff_not, v_ej, v_N, not_lt] at hc4
        refine (t_skip (ob := ob) st.regOK st.heads).mono
          (fun s4 ⟨a4, st4⟩ => ⟨hT false s4 (by rw [a4, a3]; rfl) ?_, st4.mono (by simp)⟩) le_rfl
        unfold adjX; rw [if_neg (by omega)]; simp; omega
    · simp only [Cond.eval, decide_eq_false_iff_not, v_ei, v_8, not_lt] at hc3
      refine (t_skip (ob := ob) st.regOK st.heads).mono
        (fun s4 ⟨a4, st4⟩ => ⟨hT false s4 (by rw [a4, a3]; rfl) ?_, st4.mono (by simp)⟩) le_rfl
      unfold adjX; rw [if_neg (by omega)]; simp; omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem front_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {ei ej : Reg} (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s : St NR} {n : ℕ}
    (hstd : StdPre x w n s) (hok : OParOK n w (opar s)) (hi : s.reg ei < (opar s).N)
    (hj : s.reg ej < (opar s).N) (X : Prog NR) {Q : St NR → Prop} {BX : ℕ}
    (hX : ∀ s3 : St NR,
      s3.reg (lr ob 3) = (if adjM x s.cat n (gN2 n) (opar s) (s.reg ei) (s.reg ej) then 1 else 0) →
      s3.reg (lr ob 4) = (if s.reg ei < s.reg ej then s.reg ei else s.reg ej) →
      s3.reg (lr ob 5) = (if s.reg ei < s.reg ej then s.reg ej else s.reg ei) →
      s3.reg (lr ob 1) = (if s.reg ei < s.reg ej then 0 else 1) →
      Step x w ob [lr ob 1, lr ob 3, lr ob 4, lr ob 5, lr ob 6, lr ob 7, lr ob 8, lr ob 9] s s3 →
      Terminates x w X s3 Q BX) :
    Terminates x w (.seq (pqsB ei ej ob) (.seq (adjB L ei ej ob) (.seq (maskB L ob) X))) s Q
      (5 + (20 * (w + 2) + 20 * x.length + 100 + (40 * (w + 2) + 20 * s.cat.length + 60 + BX))) := by
  obtain ⟨hn1, hLx, hG, hR, hH, hU, hWide⟩ := hstd
  obtain ⟨hW4, _, _, _⟩ := wide_facts hWide
  have hLC : x.length ≤ s.cat.length := L_le_C ⟨hn1, hLx, hG, hR, hH, hU, hWide⟩
  have hEB : gEB n ≤ s.cat.length := gEB_le_C ⟨hn1, hLx, hG, hR, hH, hU, hWide⟩
  obtain ⟨hN, hdn, _, _, _, _, _, _, hmk, _⟩ := hok
  have hw1 : 1 < 2 ^ w := by omega
  set i := s.reg ei with hi_def
  set j := s.reg ej with hj_def
  set P := opar s with hP
  have hNd : P.N = n + P.d := hN
  refine (pqs_spec hob hei hej hR hH hw1).seq fun s1 ⟨a4, a5, a1, st1⟩ => ?_
  have m1 : ∀ r ∈ [lr ob 4, lr ob 5, lr ob 1], Scr ob oScr r := by simp [lr_scr hob]
  have v1 : ∀ q : Reg, q.val < 64 → s1.reg q = s.reg q := fun q hq => st1.low m1 h64 hq
  refine (adj_spec L hL h64 hob hei hej st1.regOK st1.heads (n := n) (d := P.d)
    (by rw [v1 RN (by decide)]; exact hG.1) (by rw [v1 RDd (by decide)]; try rfl)
    (by rw [st1.ext m1 hei]; omega) (by rw [st1.ext m1 hej]; omega) hdn hLx
    (by omega)).seq fun s2 ⟨t2, st2⟩ => ?_
  have m2 : ∀ r ∈ [lr ob 8, lr ob 3, lr ob 6], Scr ob oScr r := by simp [lr_scr hob]
  have m12 : ∀ r ∈ [lr ob 4, lr ob 5, lr ob 1] ++ [lr ob 8, lr ob 3, lr ob 6], Scr ob oScr r := by
    simp [lr_scr hob]
  have st12 := st1.trans st2
  have v2 : ∀ q : Reg, q.val < 64 → s2.reg q = s.reg q := fun q hq => st12.low m12 h64 hq
  have hc2 : s2.cat = s.cat := st12.cat
  have hpq : (if i < j then i else j) * gN2 n + (if i < j then j else i) < gS n := by
    apply idx_lt hdn <;> split_ifs <;> omega
  refine ((mask_spec L hL h64 hob st2.regOK st2.heads (b := adjX x n P.d i j)
    (p := if i < j then i else j) (q := if i < j then j else i) (n2 := gN2 n) (mf := P.mf)
    (mb := P.mb) (mst := P.mst)
    (by rw [t2, st1.ext m1 hei, st1.ext m1 hej])
    (by rw [st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), a4])
    (by rw [st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), a5])
    (by rw [v2 RN2 (by decide)]; exact hG.2.1) (by rw [v2 RMf (by decide)]; try rfl)
    (by rw [v2 RMb (by decide)]; try rfl) (by rw [v2 RMst (by decide)]; try rfl)
    (by rw [hc2]; have := gS_le_gEB n; omega)
    (fun hmf => by rw [hc2]; have := hmk hmf _ hpq; omega)
    (by rw [hc2]; exact hW4)).mono (fun s h => h) (le_of_eq (by rw [hc2]))).seq
      fun s3 ⟨t3, st3⟩ => ?_
  have st123 := st12.trans st3
  apply hX s3
  · have hmn : (if i < j then i else j) = min i j := by
      rcases lt_or_ge i j with h | h
      · simp [h, min_eq_left h.le]
      · simp [not_lt.2 h, min_eq_right h]
    have hmx : (if i < j then j else i) = max i j := by
      rcases lt_or_ge i j with h | h
      · simp [h, max_eq_right h.le]
      · simp [not_lt.2 h, max_eq_left h]
    rw [t3, hc2, hmn, hmx]
    rfl
  · rw [st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)),
      st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), a4]
  · rw [st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)),
      st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), a5]
  · rw [st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)),
      st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), a1]
  · exact st123.mono (by simp)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
theorem wide_b {n C w : ℕ} (h : WideOK n C w) : 4 * 2 ^ gB n < 2 ^ w ∧ 4 * gK n < 2 ^ w := by
  unfold WideOK at h
  have h2b : 0 < 2 ^ gB n := Nat.pos_of_ne_zero (by positivity)
  generalize hY : 2 ^ gB n + C + gK n + 16 = Y at h
  have hY16 : 16 ≤ Y := by omega
  have h7 : 4 ≤ Y ^ 7 := by
    calc 4 ≤ 16 := by norm_num
      _ ≤ Y := hY16
      _ ≤ Y ^ 7 := Nat.le_self_pow (by norm_num) Y
  have hY8 : 4 * Y ≤ Y ^ 8 := by rw [pow_succ]; nlinarith
  constructor <;> omega
theorem opar_eq_of {s s' : St NR} (h : ∀ q : Reg, q.val < 64 → s'.reg q = s.reg q) :
    opar s' = opar s := by
  unfold opar
  rw [h RDim (by decide), h RDd (by decide), h RSb (by decide), h RSt (by decide),
    h RSw (by decide), h RSp (by decide), h RPe (by decide), h RPi (by decide), h RPy (by decide),
    h RZf (by decide), h RZu (by decide), h RMf (by decide), h RMb (by decide), h RMst (by decide),
    h RWb (by decide), h RWst (by decide), h RWw (by decide), h RMd (by decide), h RMi (by decide),
    h RMj (by decide)]
theorem or_globals_of {n : ℕ} {s s' : St NR} (h : ∀ q : Reg, q.val < 64 → s'.reg q = s.reg q)
    (hg : Globals n s) : Globals n s' := by
  unfold Globals at *
  rw [h RN (by decide), h RN2 (by decide), h RS (by decide), h RLg (by decide), h RB (by decide),
    h RBS (by decide), h RK (by decide), h Rs (by decide), h REB (by decide), h RY (by decide),
    h RRA (by decide), h RRB (by decide), h RRC (by decide), h R4Lg (by decide)]
  exact hg
theorem or_stdPre_of {x : List Bool} {w n : ℕ} {s s' : St NR}
    (h : ∀ q : Reg, q.val < 64 → s'.reg q = s.reg q) (hl : s'.cat.length = s.cat.length)
    (hR : RegOK w s') (hH : HeadsOK x s') (hs : StdPre x w n s) : StdPre x w n s' := by
  obtain ⟨h1, h2, h3, _, _, h6, h7⟩ := hs
  exact ⟨h1, h2, or_globals_of h h3, hR, hH, hl ▸ h6, hl ▸ h7⟩
theorem bitsVal_congr {c c' : List Bool} {a len : ℕ}
    (h : ∀ k, a ≤ k → k < a + len → c.getD k false = c'.getD k false) :
    bitsVal c a len = bitsVal c' a len := by
  unfold bitsVal
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [h (a + i) (by omega) (by omega)]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem aV_le {cat : List Bool} {n2 : ℕ} {P : OPar} {b : ℕ} (hsw : 2 ^ P.sw ≤ 2 ^ b) (hsp : P.sp ≤ 1)
    (hpy : P.py ≤ 2 ^ b) (i j : ℕ) : aV cat n2 P i j ≤ 2 ^ b := by
  unfold aV srcV
  split_ifs
  · exact hpy
  · have := bitsVal_lt cat P.sw (P.sb + (i * n2 + j) * P.st); omega
theorem core1_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {ei ej : Reg} (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s : St NR} {n : ℕ}
    (hstd : StdPre x w n s) (hok : OParOK n w (opar s)) (hi : s.reg ei < (opar s).N)
    (hj : s.reg ej < (opar s).N) (hV : s.reg (lr ob 0) = 0) (hHz : s.reg (lr ob 2) = 0) :
    Terminates x w (core1 L ei ej ob) s (fun s' =>
      sgn (s'.reg (lr ob 1)) * (s'.reg (lr ob 0) : ℤ) =
        (if adjM x s.cat n (gN2 n) (opar s) (s.reg ei) (s.reg ej) then
          (if s.reg ei < s.reg ej then (aV s.cat (gN2 n) (opar s) (s.reg ei) (s.reg ej) : ℤ)
           else -(aV s.cat (gN2 n) (opar s) (s.reg ej) (s.reg ei) : ℤ)) else 0) ∧
      s'.reg (lr ob 2) = 0 ∧ 2 * s'.reg (lr ob 0) < 2 ^ w ∧
      Step x w ob [lr ob 0, lr ob 1, lr ob 2, lr ob 3, lr ob 4, lr ob 5, lr ob 6, lr ob 7, lr ob 8,
        lr ob 9, lr ob 10] s s')
      (200 * (w + 2) + 20 * x.length + 100 * s.cat.length + 300) := by
  have hstd' := hstd
  obtain ⟨hn1, hLx, hG, hR, hH, hU, hWide⟩ := hstd'
  obtain ⟨hW4, _, _, _⟩ := wide_facts hWide
  obtain ⟨hWb, _⟩ := wide_b hWide
  have hEB : gEB n ≤ s.cat.length := gEB_le_C hstd
  have hok' := hok
  obtain ⟨hN, hdn, hswl, hsp, _, _, _, hfld, _, hb1, hb2⟩ := hok'
  set i := s.reg ei with hi_def
  set j := s.reg ej with hj_def
  set P := opar s with hP
  unfold core1
  refine (front_spec L hL h64 hob hei hej hstd hok hi hj _
    (BX := 40 * (w + 2) + 20 * s.cat.length + 41) (fun s3 t3 p3 q3 g3 st3 => ?_)).mono
    (fun s h => h) (by omega)
  have m3 : ∀ r ∈ [lr ob 1, lr ob 3, lr ob 4, lr ob 5, lr ob 6, lr ob 7, lr ob 8, lr ob 9],
      Scr ob oScr r := by simp [lr_scr hob]
  have v3 : ∀ q : Reg, q.val < 64 → s3.reg q = s.reg q := fun q hq => st3.low m3 h64 hq
  have hc3 : s3.cat = s.cat := st3.cat
  have hV3 : s3.reg (lr ob 0) = 0 := by
    rw [st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hV]
  have hH3 : s3.reg (lr ob 2) = 0 := by
    rw [st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hHz]
  apply Terminates.ite (B := 40 * (w + 2) + 20 * s.cat.length + 40)
  · intro hc
    simp only [Cond.eval, beq_iff_eq, t3] at hc
    have hadj : adjM x s.cat n (gN2 n) P i j = false := by
      revert hc; cases adjM x s.cat n (gN2 n) P i j <;> simp
    refine (t_skip (ob := ob) st3.regOK st3.heads).mono
      (fun s' ⟨h1, h2⟩ => ⟨?_, ?_, ?_, (st3.trans h2).mono (by simp)⟩) le_rfl
    · rw [h1, hV3, hadj]; simp
    · rw [h1, hH3]
    · rw [h1, hV3]; omega
  · intro hc
    simp only [Cond.eval, beq_iff_eq, t3] at hc
    have hadj : adjM x s.cat n (gN2 n) P i j = true := by
      revert hc; cases adjM x s.cat n (gN2 n) P i j <;> simp
    have hpq : (if i < j then i else j) * gN2 n + (if i < j then j else i) < gS n := by
      apply idx_lt hdn <;> split_ifs <;> omega
    have hS := gS_le_gEB n
    refine (val_spec L hL h64 hob st3.regOK st3.heads (n2 := gN2 n) (pe := P.pe) (pi := P.pi)
      (py := P.py) (sb := P.sb) (st := P.st) (sw := P.sw) (sp := P.sp) p3 q3
      (by rw [v3 RN2 (by decide)]; exact hG.2.1) (by rw [v3 RPe (by decide)]; try rfl)
      (by rw [v3 RPi (by decide)]; try rfl) (by rw [v3 RPy (by decide)]; try rfl)
      (by rw [v3 RSb (by decide)]; try rfl) (by rw [v3 RSt (by decide)]; try rfl)
      (by rw [v3 RSw (by decide)]; try rfl) (by rw [v3 RSp (by decide)]; try rfl)
      (by rw [hc3]; exact le_trans (le_of_lt hpq) (le_trans hS hEB))
      (by rw [hc3]; exact le_trans (hfld _ hpq) hEB) hswl (by omega)
      (by rw [hc3]; exact hW4)).mono
      (fun s' ⟨h6, h0, h2⟩ => ⟨?_, ?_, ?_, (st3.trans h2).mono (by simp)⟩) (by rw [hc3])
    · have hS' : s'.reg (lr ob 1) = s3.reg (lr ob 1) :=
        h2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num))
      rw [hS', g3, h0, hc3, if_pos hadj]
      have hav : ∀ p q, (if P.pe ≠ 0 ∧ p * gN2 n + q = P.pi then P.py else
          bitsVal s.cat (P.sb + (p * gN2 n + q) * P.st) P.sw + P.sp) = aV s.cat (gN2 n) P p q := by
        intro p q; rfl
      rw [hav]
      by_cases hij : s.reg ei < s.reg ej
      · simp only [hij, if_true, sgn]; rw [if_pos (show i < j from hij)]; simp; rfl
      · simp only [hij, if_false, sgn]; rw [if_neg (show ¬ i < j from hij)]; simp; rfl
    · rw [h2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hH3]
    · rw [h0]
      have := aV_le (cat := s.cat) (n2 := gN2 n) (P := P) hb1 hsp hb2
        (if i < j then i else j) (if i < j then j else i)
      have hav : (if P.pe ≠ 0 ∧ (if i < j then i else j) * gN2 n + (if i < j then j else i) = P.pi
          then P.py else bitsVal s3.cat (P.sb + ((if i < j then i else j) * gN2 n +
            (if i < j then j else i)) * P.st) P.sw + P.sp) =
          aV s.cat (gN2 n) P (if i < j then i else j) (if i < j then j else i) := by
        rw [hc3]; rfl
      rw [hav]; omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
section
variable {x c c' : List Bool} {n w : ℕ} {P : OPar}
theorem or_aV_congr (hok : OParOK n w P) (hc : ∀ k, k < gEB n → c.getD k false = c'.getD k false)
    {p q : ℕ} (hp : p < P.N) (hq : q < P.N) : aV c (gN2 n) P p q = aV c' (gN2 n) P p q := by
  obtain ⟨hN, hdn, _, _, _, _, _, hfld, _, _⟩ := hok
  have he := idx_lt hdn (show p < n + P.d by omega) (show q < n + P.d by omega)
  unfold aV srcV
  rw [bitsVal_congr (fun k h1 h2 => hc k (by have := hfld _ he; omega))]
theorem keepM_congr (hok : OParOK n w P) (hc : ∀ k, k < gEB n → c.getD k false = c'.getD k false)
    {i j : ℕ} (hi : i < P.N) (hj : j < P.N) : keepM c (gN2 n) P i j = keepM c' (gN2 n) P i j := by
  obtain ⟨hN, hdn, _, _, _, _, _, _, hmk, _⟩ := hok
  unfold keepM
  by_cases hmf : P.mf = 0
  · simp [hmf]
  · have he := idx_lt hdn (show min i j < n + P.d by omega) (show max i j < n + P.d by omega)
    rw [hc _ (hmk hmf _ he)]
theorem tutteZ_congr (hok : OParOK n w P) (hc : ∀ k, k < gEB n → c.getD k false = c'.getD k false)
    {i j : ℕ} (hi : i < P.N) (hj : j < P.N) :
    tutteZ x c n (gN2 n) P i j = tutteZ x c' n (gN2 n) P i j := by
  unfold tutteZ adjM
  rw [keepM_congr hok hc hi hj, or_aV_congr hok hc hi hj, or_aV_congr hok hc hj hi]
theorem wV_congr (hok : OPar2OK n w P) (hc : ∀ k, k < gEB n → c.getD k false = c'.getD k false)
    {p q : ℕ} (hp : p < P.N) (hq : q < P.N) : wV c (gN2 n) P p q = wV c' (gN2 n) P p q := by
  obtain ⟨⟨hN, hdn, _⟩, _, _, _, _, hwf⟩ := hok
  have he := idx_lt hdn (show p < n + P.d by omega) (show q < n + P.d by omega)
  unfold wV
  rw [bitsVal_congr (fun k h1 h2 => hc k (by have := hwf _ he; omega))]
theorem wZ_congr (hok : OPar2OK n w P) (hc : ∀ k, k < gEB n → c.getD k false = c'.getD k false)
    {i j σ : ℕ} (hi : i < P.N) (hj : j < P.N) :
    wZ x c n (gN2 n) σ P i j = wZ x c' n (gN2 n) σ P i j := by
  unfold wZ wZ0 adjM
  rw [keepM_congr hok.1 hc hi hj, or_aV_congr hok.1 hc hi hj, or_aV_congr hok.1 hc hj hi,
    wV_congr hok hc hi hj, wV_congr hok hc hj hi]
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def locs (ob : ℕ) : List Reg :=
  [lr ob 0, lr ob 1, lr ob 2, lr ob 3, lr ob 4, lr ob 5, lr ob 6, lr ob 7, lr ob 8, lr ob 9,
   lr ob 10, lr ob 11, lr ob 12, lr ob 13, lr ob 14, lr ob 15]
theorem locs_scr {ob : ℕ} (hob : ob + 24 ≤ NR) : ∀ r ∈ locs ob, Scr ob oScr r := by
  simp [locs, lr_scr hob]
theorem orPrelude_spec {ob : ℕ} (hob : ob + 24 ≤ NR) {s : St NR} (hR : RegOK w s)
    (hH : HeadsOK x s) :
    Terminates x w (orPrelude ob) s (fun s' => s'.reg (lr ob 0) = 0 ∧ s'.reg (lr ob 1) = 0 ∧
      s'.reg (lr ob 2) = 0 ∧ Step x w ob [lr ob 0, lr ob 1, lr ob 2] s s') 3 := by
  refine ((t_clr (ob := ob) hR hH (lr ob 0)).seq fun s1 ⟨a1, st1⟩ =>
    ((t_clr (ob := ob) st1.regOK st1.heads (lr ob 1)).seq fun s2 ⟨a2, st2⟩ =>
    (t_clr (ob := ob) st2.regOK st2.heads (lr ob 2)).mono (fun s3 ⟨a3, st3⟩ => ?_) le_rfl))
  refine ⟨?_, ?_, a3, ((st1.trans st2).trans st3).mono (by simp)⟩
  · rw [st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)),
      st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), a1]
  · rw [st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), a2]
theorem outB_spec {ob : ℕ} (hob : ob + 24 ≤ NR) {osg omag osh : Reg}
    (h1 : ¬ Scr ob oScr osg) (h2 : ¬ Scr ob oScr omag) (h3 : ¬ Scr ob oScr osh)
    (d12 : osg ≠ omag) (d13 : osg ≠ osh) (d23 : omag ≠ osh) {s : St NR} (hR : RegOK w s)
    (hH : HeadsOK x s) :
    Terminates x w (outB osg omag osh ob) s (fun s' => s'.reg osg = s.reg (lr ob 1) ∧
      s'.reg omag = s.reg (lr ob 0) ∧ s'.reg osh = s.reg (lr ob 2) ∧
      Step x w ob [osg, omag, osh] s s') 3 := by
  refine ((t_mov (ob := ob) hR hH osg (lr ob 1)).seq fun s1 ⟨a1, st1⟩ =>
    ((t_mov (ob := ob) st1.regOK st1.heads omag (lr ob 0)).seq fun s2 ⟨a2, st2⟩ =>
    (t_mov (ob := ob) st2.regOK st2.heads osh (lr ob 2)).mono (fun s3 ⟨a3, st3⟩ => ?_) le_rfl))
  have e1 : ∀ j, j < 24 → osg ≠ lr ob j := fun j hj => ext_ne_lr hob h1 hj
  have e2 : ∀ j, j < 24 → omag ≠ lr ob j := fun j hj => ext_ne_lr hob h2 hj
  refine ⟨?_, ?_, ?_, ((st1.trans st2).trans st3).mono (by simp)⟩
  · rw [st3.reg (by simpa using d13) (ext_nlib h1), st2.reg (by simpa using d12) (ext_nlib h1), a1]
  · rw [st3.reg (by simpa using d23) (ext_nlib h2), a2,
      st1.reg (by simpa using (e1 0 (by norm_num)).symm) (lr_nlib hob (by norm_num))]
  · rw [a3, st2.reg (by simpa using (e2 2 (by norm_num)).symm) (lr_nlib hob (by norm_num)),
      st1.reg (by simpa using (e1 2 (by norm_num)).symm) (lr_nlib hob (by norm_num))]
theorem zchk_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {ei ej : Reg} (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s : St NR} {n : ℕ}
    (hstd : StdPre x w n s) (hok : OParOK n w (opar s)) (hi : s.reg ei < (opar s).N)
    (hj : s.reg ej < (opar s).N) (hV : s.reg (lr ob 0) = 0) (hS0 : s.reg (lr ob 1) = 0)
    (hHz : s.reg (lr ob 2) = 0) :
    Terminates x w (zchk L ei ej ob) s (fun s' =>
      sgn (s'.reg (lr ob 1)) * (s'.reg (lr ob 0) : ℤ) =
        tutteZ x s.cat n (gN2 n) (opar s) (s.reg ei) (s.reg ej) ∧
      s'.reg (lr ob 2) = 0 ∧ 2 * s'.reg (lr ob 0) < 2 ^ w ∧ Step x w ob (locs ob) s s')
      (200 * (w + 2) + 20 * x.length + 100 * s.cat.length + 305) := by
  have hR := hstd.2.2.2.1
  have hH := hstd.2.2.2.2.1
  set Bc := 200 * (w + 2) + 20 * x.length + 100 * s.cat.length + 300 with hBc
  set P := opar s with hP
  have hCore : ¬ (P.zf ≠ 0 ∧ (s.reg ei = P.zu ∨ s.reg ej = P.zu)) →
      Terminates x w (core1 L ei ej ob) s (fun s' =>
        sgn (s'.reg (lr ob 1)) * (s'.reg (lr ob 0) : ℤ) =
          tutteZ x s.cat n (gN2 n) P (s.reg ei) (s.reg ej) ∧
        s'.reg (lr ob 2) = 0 ∧ 2 * s'.reg (lr ob 0) < 2 ^ w ∧ Step x w ob (locs ob) s s') Bc := by
    intro hnz
    refine (core1_spec L hL h64 hob hei hej hstd hok hi hj hV hHz).mono
      (fun s' ⟨h1, h2, h3, h4⟩ => ⟨?_, h2, h3, h4.mono (by simp [locs])⟩) le_rfl
    rw [h1]; unfold tutteZ; rw [if_neg hnz]
  have hSkip : (P.zf ≠ 0 ∧ (s.reg ei = P.zu ∨ s.reg ej = P.zu)) →
      Terminates x w (.skip : Prog NR) s (fun s' =>
        sgn (s'.reg (lr ob 1)) * (s'.reg (lr ob 0) : ℤ) =
          tutteZ x s.cat n (gN2 n) P (s.reg ei) (s.reg ej) ∧
        s'.reg (lr ob 2) = 0 ∧ 2 * s'.reg (lr ob 0) < 2 ^ w ∧ Step x w ob (locs ob) s s') Bc := by
    intro hz
    refine (t_skip (ob := ob) hR hH).mono (fun s' ⟨h1, h2⟩ => ⟨?_, ?_, ?_, h2.mono (by simp)⟩) le_rfl
    · rw [h1, hV]; unfold tutteZ; rw [if_pos hz]; simp
    · rw [h1, hHz]
    · rw [h1, hV]; positivity
  have hX : s.reg ei ≠ P.zu → P.zf ≠ 0 → Terminates x w (unlessEq ej RZu (core1 L ei ej ob)) s
      (fun s' => sgn (s'.reg (lr ob 1)) * (s'.reg (lr ob 0) : ℤ) =
          tutteZ x s.cat n (gN2 n) P (s.reg ei) (s.reg ej) ∧
        s'.reg (lr ob 2) = 0 ∧ 2 * s'.reg (lr ob 0) < 2 ^ w ∧ Step x w ob (locs ob) s s')
      (Bc + 2) := by
    intro hne hzf
    unfold unlessEq
    apply Terminates.ite (B := Bc + 1)
    · intro hc; simp only [Cond.eval, decide_eq_true_eq] at hc
      exact (hCore (by rintro ⟨_, h | h⟩ <;> [exact hne h; (change s.reg ej = s.reg RZu at h; omega)])).mono
        (fun s h => h) (by omega)
    · intro hc; simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc
      apply Terminates.ite (B := Bc)
      · intro hc2; simp only [Cond.eval, decide_eq_true_eq] at hc2
        exact hCore (by rintro ⟨_, h | h⟩ <;> [exact hne h; (change s.reg ej = s.reg RZu at h; omega)])
      · intro hc2; simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc2
        exact hSkip ⟨hzf, Or.inr (by change s.reg ej = s.reg RZu; omega)⟩
  unfold zchk unlessEq
  apply Terminates.ite (B := Bc + 4)
  · intro hc; simp only [Cond.eval, beq_iff_eq] at hc
    exact (hCore (by rintro ⟨h, _⟩; exact h hc)).mono (fun s h => h) (by omega)
  · intro hc; simp only [Cond.eval, beq_iff_eq] at hc
    have hzf : P.zf ≠ 0 := by change s.reg RZf ≠ 0; simpa using hc
    apply Terminates.ite (B := Bc + 3)
    · intro hc2; simp only [Cond.eval, decide_eq_true_eq] at hc2
      exact (hX (by change s.reg ei ≠ s.reg RZu; omega) hzf).mono (fun s h => h) (by omega)
    · intro hc2; simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc2
      apply Terminates.ite (B := Bc + 2)
      · intro hc3; simp only [Cond.eval, decide_eq_true_eq] at hc3
        exact hX (by change s.reg ei ≠ s.reg RZu; omega) hzf
      · intro hc3; simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc3
        exact (hSkip ⟨hzf, Or.inl (by change s.reg ei = s.reg RZu; omega)⟩).mono (fun s h => h)
          (by omega)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
theorem ent1_ok (L : LibOps) (hL : LibOK L) : ∀ (x : List Bool) (w n : ℕ) (s0 : St NR),
    StdPre x w n s0 → OParOK n w (opar s0) →
    EntOKZ x w (ent1 L) oScr (OInv n s0) (opar s0).N (tutteZ x s0.cat n (gN2 n) (opar s0))
      (entCost x.length s0.cat.length w) := by
  intro x w n s0 hstd hok ei ej osg omag osh ob s hob h64 _ hext hnd hinv hR hH hi hj
  have hob' : ob + 24 ≤ NR := hob
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hext
  obtain ⟨xei, xej, xsg, xmg, xsh⟩ := hext
  have d12 : osg ≠ omag := fun h => by subst h; simp at hnd
  have d13 : osg ≠ osh := fun h => by subst h; simp at hnd
  have d23 : omag ≠ osh := fun h => by subst h; simp at hnd
  obtain ⟨hlow, hlen, hcat⟩ := hinv
  have hstdS : StdPre x w n s := or_stdPre_of hlow hlen hR hH hstd
  have hoparS : opar s = opar s0 := opar_eq_of hlow
  unfold ent1
  refine ((orPrelude_spec (x := x) (w := w) hob' hR hH).seq fun s1 ⟨v1, g1, h1', st1⟩ =>
    (((zchk_spec (x := x) (w := w) L hL h64 hob' xei xej (n := n) ?_ ?_ ?_ ?_ v1 g1 h1').seq fun s2 ⟨z1, z2, z3, st2⟩ =>
    (outB_spec (x := x) (w := w) hob' xsg xmg xsh d12 d13 d23 st2.regOK st2.heads).mono
      (fun s3 ⟨o1, o2, o3, st3⟩ => ?_) le_rfl).mono (fun s h => h)
      (show _ ≤ 200 * (w + 2) + 20 * x.length + 100 * s.cat.length + 308 by rw [st1.cat]))).mono
      (fun s h => h) ?_
  · exact or_stdPre_of (fun q hq => (st1.low (by simp [lr_scr hob']) h64 hq).trans (hlow q hq))
      (by rw [st1.cat, hlen]) st1.regOK st1.heads hstd
  · rw [opar_eq_of (fun q hq => st1.low (by simp [lr_scr hob']) h64 hq), hoparS]; exact hok
  · rw [opar_eq_of (fun q hq => st1.low (by simp [lr_scr hob']) h64 hq), hoparS,
      st1.ext (by simp [lr_scr hob']) xei]; exact hi
  · rw [opar_eq_of (fun q hq => st1.low (by simp [lr_scr hob']) h64 hq), hoparS,
      st1.ext (by simp [lr_scr hob']) xej]; exact hj
  · have hC : s.cat.length = s0.cat.length := hlen
    have hLC : x.length ≤ s0.cat.length := L_le_C hstd
    rw [hC]
    unfold entCost
    omega
  · have m1 : ∀ r ∈ [lr ob 0, lr ob 1, lr ob 2], Scr ob oScr r := by simp [lr_scr hob']
    have hop1 : opar s1 = opar s0 := by
      rw [opar_eq_of (fun q hq => st1.low m1 h64 hq), hoparS]
    have hc1 : s1.cat = s.cat := st1.cat
    have hi1 : s1.reg ei = s.reg ei := st1.ext m1 xei
    have hj1 : s1.reg ej = s.reg ej := st1.ext m1 xej
    refine ⟨?_, ?_, ⟨fun q hq => ?_, ?_, ?_⟩, st3.regOK, st3.heads, ?_⟩
    · rw [o1, o2, o3, z2]
      unfold entVal
      simp only [pow_zero, mul_one]
      rw [z1, hop1, hc1, hi1, hj1]
      exact tutteZ_congr hok (fun k hk => (hcat k hk)) hi hj
    · rw [o3, z2]
    · simp only [not_or] at hq
      obtain ⟨q1, q2, q3, q4⟩ := hq
      have hl := locs_scr hob'
      rw [st3.reg (by simp [q1, q2, q3]) (ext_nlib q4), st2.ext hl q4, st1.ext m1 q4]
    · rw [st3.cat, st2.cat, st1.cat]
    · rw [st3.2.2.1, st2.2.2.1, st1.2.2.1]
    · rw [o2]; exact z3
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem core2_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {ei ej : Reg} (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s : St NR} {n : ℕ}
    (hstd : StdPre x w n s) (hok2 : OPar2OK n w (opar s)) (hi : s.reg ei < (opar s).N)
    (hj : s.reg ej < (opar s).N) (hV : s.reg (lr ob 0) = 0) (hHz : s.reg (lr ob 2) = 0) :
    Terminates x w (core2 L ei ej ob) s (fun s' =>
      entVal (s'.reg (lr ob 1)) (s'.reg (lr ob 0)) (s'.reg (lr ob 2)) =
        wZ0 x s.cat n (gN2 n) (gs n) (opar s) (s.reg ei) (s.reg ej) ∧
      2 * s'.reg (lr ob 0) < 2 ^ w ∧
      Step x w ob [lr ob 0, lr ob 1, lr ob 2, lr ob 3, lr ob 4, lr ob 5, lr ob 6, lr ob 7, lr ob 8,
        lr ob 9, lr ob 10] s s')
      (300 * (w + 2) + 20 * x.length + 100 * s.cat.length + 300) := by
  have hstd' := hstd
  obtain ⟨hn1, hLx, hG, hR, hH, hU, hWide⟩ := hstd'
  obtain ⟨hW4, _, _, _⟩ := wide_facts hWide
  obtain ⟨hWb, _⟩ := wide_b hWide
  have hEB : gEB n ≤ s.cat.length := gEB_le_C hstd
  have hok := hok2.1
  obtain ⟨_, _, _, hwwb, _, hwfld⟩ := hok2
  have hok' := hok
  obtain ⟨hN, hdn, hswl, hsp, _, _, _, hfld, _, hb1, hb2⟩ := hok'
  set i := s.reg ei with hi_def
  set j := s.reg ej with hj_def
  set P := opar s with hP
  have hsig := sigma_bound hn1
  have hKw := (wide_b hWide).2
  have hbw := (wide_facts hWide).2.2.2
  unfold core2
  refine (front_spec L hL h64 hob hei hej hstd hok hi hj _
    (BX := 80 * (w + 2) + 40 * s.cat.length + 66) (fun s3 t3 p3 q3 g3 st3 => ?_)).mono
    (fun s h => h) (by omega)
  have m3 : ∀ r ∈ [lr ob 1, lr ob 3, lr ob 4, lr ob 5, lr ob 6, lr ob 7, lr ob 8, lr ob 9],
      Scr ob oScr r := by simp [lr_scr hob]
  have v3 : ∀ q : Reg, q.val < 64 → s3.reg q = s.reg q := fun q hq => st3.low m3 h64 hq
  have hc3 : s3.cat = s.cat := st3.cat
  have hV3 : s3.reg (lr ob 0) = 0 := by
    rw [st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hV]
  have hH3 : s3.reg (lr ob 2) = 0 := by
    rw [st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hHz]
  apply Terminates.ite (B := 80 * (w + 2) + 40 * s.cat.length + 65)
  · intro hc
    simp only [Cond.eval, beq_iff_eq, t3] at hc
    have hadj : adjM x s.cat n (gN2 n) P i j = false := by
      revert hc; cases adjM x s.cat n (gN2 n) P i j <;> simp
    refine (t_skip (ob := ob) st3.regOK st3.heads).mono
      (fun s' ⟨h1, h2⟩ => ⟨?_, ?_, (st3.trans h2).mono (by simp)⟩) le_rfl
    · rw [h1, hV3, hH3]; unfold wZ0; rw [hadj]; simp [entVal]
    · rw [h1, hV3]; omega
  · intro hc
    simp only [Cond.eval, beq_iff_eq, t3] at hc
    have hadj : adjM x s.cat n (gN2 n) P i j = true := by
      revert hc; cases adjM x s.cat n (gN2 n) P i j <;> simp
    have hpq : (if i < j then i else j) * gN2 n + (if i < j then j else i) < gS n := by
      apply idx_lt hdn <;> split_ifs <;> omega
    have hS := gS_le_gEB n
    refine (((val_spec L hL h64 hob st3.regOK st3.heads (n2 := gN2 n) (pe := P.pe) (pi := P.pi)
      (py := P.py) (sb := P.sb) (st := P.st) (sw := P.sw) (sp := P.sp) p3 q3
      (by rw [v3 RN2 (by decide)]; exact hG.2.1) (by rw [v3 RPe (by decide)]; try rfl)
      (by rw [v3 RPi (by decide)]; try rfl) (by rw [v3 RPy (by decide)]; try rfl)
      (by rw [v3 RSb (by decide)]; try rfl) (by rw [v3 RSt (by decide)]; try rfl)
      (by rw [v3 RSw (by decide)]; try rfl) (by rw [v3 RSp (by decide)]; try rfl)
      (by rw [hc3]; exact le_trans (le_of_lt hpq) (le_trans hS hEB))
      (by rw [hc3]; exact le_trans (hfld _ hpq) hEB) hswl (by omega)
      (by rw [hc3]; exact hW4)).mono (fun s h => h) (le_of_eq (by rw [hc3]))).seq
      fun s4 ⟨h6, h0, h2⟩ => ?_).mono (fun s h => h)
      (show 40 * (w + 2) + 20 * s.cat.length + 40 + (40 * (w + 2) + 20 * s.cat.length + 25) ≤ _ by
        omega)
    have st34 := st3.trans h2
    have m34 : ∀ r ∈ [lr ob 1, lr ob 3, lr ob 4, lr ob 5, lr ob 6, lr ob 7, lr ob 8, lr ob 9] ++
        [lr ob 6, lr ob 7, lr ob 0], Scr ob oScr r := by simp [lr_scr hob]
    have v4 : ∀ q : Reg, q.val < 64 → s4.reg q = s.reg q := fun q hq => st34.low m34 h64 hq
    have hc4 : s4.cat = s.cat := st34.cat
    refine ((sh_spec L hL h64 hob st34.regOK st34.heads (wb := P.wb) (wst := P.wst) (ww := P.ww)
      (σ := gs n) h6 (by rw [v4 RWb (by decide)]; try rfl) (by rw [v4 RWst (by decide)]; try rfl)
      (by rw [v4 RWw (by decide)]; try rfl) (by rw [v4 Rs (by decide)]; exact hG.2.2.2.2.2.2.2.1)
      (by rw [hc4]; exact le_trans (hwfld _ hpq) hEB) (by omega) ?_
      (by rw [hc4]; exact hW4)).mono
      (fun s' ⟨hH', h5⟩ => ⟨?_, ?_, (st34.trans h5).mono (by simp)⟩) (by rw [hc4]))
    · have : gs n * 2 ^ P.ww ≤ gs n * 2 ^ gB n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hwwb)
      omega
    · have hS' : s'.reg (lr ob 1) = s3.reg (lr ob 1) := by
        rw [h5.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)),
          h2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num))]
      have hV' : s'.reg (lr ob 0) = s4.reg (lr ob 0) :=
        h5.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num))
      rw [hS', g3, hV', h0, hH', hc3, hc4]
      unfold wZ0
      rw [if_pos hadj]
      have hav : ∀ p q, (if P.pe ≠ 0 ∧ p * gN2 n + q = P.pi then P.py else
          bitsVal s.cat (P.sb + (p * gN2 n + q) * P.st) P.sw + P.sp) = aV s.cat (gN2 n) P p q := by
        intro p q; rfl
      have hwv : ∀ p q, bitsVal s.cat (P.wb + (p * gN2 n + q) * P.wst) P.ww = wV s.cat (gN2 n) P p q := by
        intro p q; rfl
      rw [hav, hwv]
      by_cases hij : s.reg ei < s.reg ej
      · simp only [hij, if_true, sgn, entVal]; rw [if_pos (show i < j from hij)]; push_cast; ring_nf; rfl
      · simp only [hij, if_false, sgn, entVal]; rw [if_neg (show ¬ i < j from hij)]; push_cast; ring_nf; rfl
    · rw [h5.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), h0]
      have := aV_le (cat := s.cat) (n2 := gN2 n) (P := P) hb1 hsp hb2
        (if i < j then i else j) (if i < j then j else i)
      have hav : (if P.pe ≠ 0 ∧ (if i < j then i else j) * gN2 n + (if i < j then j else i) = P.pi
          then P.py else bitsVal s3.cat (P.sb + ((if i < j then i else j) * gN2 n +
            (if i < j then j else i)) * P.st) P.sw + P.sp) =
          aV s.cat (gN2 n) P (if i < j then i else j) (if i < j then j else i) := by
        rw [hc3]; rfl
      rw [hav]; omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem eqF_spec {ob : ℕ} (hob : ob + 24 ≤ NR) {k : ℕ} (hk : k < 16) {a b : Reg}
    (ha : a ≠ lr ob k) (hb : b ≠ lr ob k) (ha' : ¬ Scr (lbs ob) libScr a)
    (hb' : ¬ Scr (lbs ob) libScr b) {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s)
    (hw : 1 < 2 ^ w) :
    Terminates x w (eqF (lr ob k) a b) s (fun s' =>
      s'.reg (lr ob k) = (if s.reg a = s.reg b then 1 else 0) ∧ Step x w ob [lr ob k] s s') 4 := by
  show Terminates x w (Prog.seq _ _) s _ (1 + 3)
  refine (t_clr (ob := ob) hR hH (lr ob k)).seq fun s1 ⟨a1, st1⟩ => ?_
  have va : s1.reg a = s.reg a := st1.reg (by simpa using ha) ha'
  have vb : s1.reg b = s.reg b := st1.reg (by simpa using hb) hb'
  apply Terminates.ite (B := 2)
  · intro hc; simp only [Cond.eval, decide_eq_true_eq, va, vb] at hc
    refine (t_skip (ob := ob) (B := 0) st1.regOK st1.heads).mono
      (fun s' ⟨h1, h2⟩ => ⟨?_, (st1.trans h2).mono (by simp)⟩) (by norm_num)
    rw [h1, a1, if_neg (by omega)]
  · intro hc; simp only [Cond.eval, decide_eq_false_iff_not, not_lt, va, vb] at hc
    apply Terminates.ite (B := 1)
    · intro hc2; simp only [Cond.eval, decide_eq_true_eq, va, vb] at hc2
      refine (t_skip (ob := ob) (B := 0) st1.regOK st1.heads).mono
        (fun s' ⟨h1, h2⟩ => ⟨?_, (st1.trans h2).mono (by simp)⟩) (by norm_num)
      rw [h1, a1, if_neg (by omega)]
    · intro hc2; simp only [Cond.eval, decide_eq_false_iff_not, not_lt, va, vb] at hc2
      refine (t_inc (ob := ob) st1.regOK st1.heads (lr ob k) (by rw [a1]; omega)).mono
        (fun s' ⟨h1, h2⟩ => ⟨?_, (st1.trans h2).mono (by simp)⟩) le_rfl
      rw [h1, a1, if_pos (by omega)]
theorem flags_spec {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR) {ei ej : Reg}
    (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s : St NR} (hR : RegOK w s)
    (hH : HeadsOK x s) (hw : 1 < 2 ^ w) :
    Terminates x w (flagsB ei ej ob) s (fun s' =>
      s'.reg (lr ob 12) = (if s.reg ei = s.reg RMi then 1 else 0) ∧
      s'.reg (lr ob 13) = (if s.reg ej = s.reg RMj then 1 else 0) ∧
      s'.reg (lr ob 14) = (if s.reg ei = s.reg RMj then 1 else 0) ∧
      s'.reg (lr ob 15) = (if s.reg ej = s.reg RMi then 1 else 0) ∧
      Step x w ob [lr ob 12, lr ob 13, lr ob 14, lr ob 15] s s') 16 := by
  have e1 : ∀ k, k < 24 → ei ≠ lr ob k := fun k hk => ext_ne_lr hob hei hk
  have e2 : ∀ k, k < 24 → ej ≠ lr ob k := fun k hk => ext_ne_lr hob hej hk
  have ri : ∀ k, k < 24 → RMi ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have rj : ∀ k, k < 24 → RMj ≠ lr ob k := fun k hk => rg_ne_lr h64 hob (by norm_num) hk
  have ni : ¬ Scr (lbs ob) libScr RMi := rg_nlib h64 (by norm_num)
  have nj : ¬ Scr (lbs ob) libScr RMj := rg_nlib h64 (by norm_num)
  have n1 := ext_nlib hei
  have n2 := ext_nlib hej
  have m : ∀ r ∈ [lr ob 12, lr ob 13, lr ob 14, lr ob 15], Scr ob oScr r := by simp [lr_scr hob]
  refine ((eqF_spec hob (k := 12) (by norm_num) (e1 12 (by norm_num)) (ri 12 (by norm_num)) n1 ni
    hR hH hw).seq fun s1 ⟨a1, st1⟩ =>
    ((eqF_spec hob (k := 13) (by norm_num) (e2 13 (by norm_num)) (rj 13 (by norm_num)) n2 nj
    st1.regOK st1.heads hw).seq fun s2 ⟨a2, st2⟩ =>
    ((eqF_spec hob (k := 14) (by norm_num) (e1 14 (by norm_num)) (rj 14 (by norm_num)) n1 nj
    st2.regOK st2.heads hw).seq fun s3 ⟨a3, st3⟩ =>
    (eqF_spec hob (k := 15) (by norm_num) (e2 15 (by norm_num)) (ri 15 (by norm_num)) n2 ni
    st3.regOK st3.heads hw).mono (fun s4 ⟨a4, st4⟩ => ?_) le_rfl)))
  have st13 : Step x w ob ([lr ob 12] ++ [lr ob 13] ++ [lr ob 14]) s s3 := (st1.trans st2).trans st3
  have st12 : Step x w ob ([lr ob 12] ++ [lr ob 13]) s s2 := st1.trans st2
  have hm13 : ∀ r ∈ [lr ob 12] ++ [lr ob 13] ++ [lr ob 14], Scr ob oScr r := by simp [lr_scr hob]
  have hm12 : ∀ r ∈ [lr ob 12] ++ [lr ob 13], Scr ob oScr r := by simp [lr_scr hob]
  have hm1 : ∀ r ∈ [lr ob 12], Scr ob oScr r := by simp [lr_scr hob]
  refine ⟨?_, ?_, ?_, ?_, (st13.trans st4).mono (by simp)⟩
  · rw [st4.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)),
      st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)),
      st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), a1]
  · rw [st4.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)),
      st3.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), a2,
      st1.ext hm1 hej, st1.low hm1 h64 (by decide)]
  · rw [st4.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), a3,
      st12.ext hm12 hei, st12.low hm12 h64 (by decide)]
  · rw [a4, st13.ext hm13 hej, st13.low hm13 h64 (by decide)]
theorem idB_spec {ob : ℕ} (hob : ob + 24 ≤ NR) {ei ej : Reg} (hei : ¬ Scr ob oScr ei)
    (hej : ¬ Scr ob oScr ej) {s : St NR} (hR : RegOK w s) (hH : HeadsOK x s) (hw : 1 < 2 ^ w)
    (hV : s.reg (lr ob 0) = 0) :
    Terminates x w (idB ei ej ob) s (fun s' =>
      s'.reg (lr ob 0) = (if s.reg ei = s.reg ej then 1 else 0) ∧ Step x w ob [lr ob 0] s s') 3 := by
  unfold idB
  apply Terminates.ite (B := 2)
  · intro hc; simp only [Cond.eval, decide_eq_true_eq] at hc
    refine (t_skip (ob := ob) (B := 0) hR hH).mono
      (fun s' ⟨h1, h2⟩ => ⟨?_, h2.mono (by simp)⟩) (by norm_num)
    rw [h1, hV, if_neg (by omega)]
  · intro hc; simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc
    apply Terminates.ite (B := 1)
    · intro hc2; simp only [Cond.eval, decide_eq_true_eq] at hc2
      refine (t_skip (ob := ob) (B := 0) hR hH).mono
        (fun s' ⟨h1, h2⟩ => ⟨?_, h2.mono (by simp)⟩) (by norm_num)
      rw [h1, hV, if_neg (by omega)]
    · intro hc2; simp only [Cond.eval, decide_eq_false_iff_not, not_lt] at hc2
      refine (t_inc (ob := ob) hR hH (lr ob 0) (by rw [hV]; omega)).mono
        (fun s' ⟨h1, h2⟩ => ⟨?_, h2⟩) le_rfl
      rw [h1, hV, if_pos (by omega)]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def mPost (x : List Bool) (w ob n : ℕ) (ei ej : Reg) (s s' : St NR) : Prop :=
  entVal (s'.reg (lr ob 1)) (s'.reg (lr ob 0)) (s'.reg (lr ob 2)) =
    wZ x s.cat n (gN2 n) (gs n) (opar s) (s.reg ei) (s.reg ej) ∧
  2 * s'.reg (lr ob 0) < 2 ^ w ∧ Step x w ob (locs ob) s s'
abbrev c2C (x : List Bool) (w C : ℕ) : ℕ := 300 * (w + 2) + 20 * x.length + 100 * C + 300
theorem mPost_rebase {ob n : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR) {ei ej : Reg}
    (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s s1 s' : St NR} {m : List Reg}
    (st : Step x w ob m s s1) (hm : ∀ r ∈ m, r ∈ locs ob) (h : mPost x w ob n ei ej s1 s') :
    mPost x w ob n ei ej s s' := by
  have hms : ∀ r ∈ m, Scr ob oScr r := fun r hr => locs_scr hob r (hm r hr)
  have hP : opar s1 = opar s := opar_eq_of fun q hq => st.low hms h64 hq
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, (st.trans h3).mono ?_⟩
  · rw [h1, hP, st.cat, st.ext hms hei, st.ext hms hej]
  · intro q hq; rcases List.mem_append.1 hq with hq | hq
    · exact hm q hq
    · exact hq
theorem core2_after (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {ei ej : Reg} (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s s2 : St NR} {n : ℕ}
    {m : List Reg} (st : Step x w ob m s s2) (hm : ∀ r ∈ m, r ∈ locs ob)
    (hstd : StdPre x w n s) (hok2 : OPar2OK n w (opar s)) (hi : s.reg ei < (opar s).N)
    (hj : s.reg ej < (opar s).N) (hV : s2.reg (lr ob 0) = 0) (hHz : s2.reg (lr ob 2) = 0)
    (hw : wZ x s.cat n (gN2 n) (gs n) (opar s) (s.reg ei) (s.reg ej) =
       wZ0 x s.cat n (gN2 n) (gs n) (opar s) (s.reg ei) (s.reg ej)) :
    Terminates x w (core2 L ei ej ob) s2 (mPost x w ob n ei ej s) (c2C x w s.cat.length) := by
  have hms : ∀ r ∈ m, Scr ob oScr r := fun r hr => locs_scr hob r (hm r hr)
  have hlow : ∀ q : Reg, q.val < 64 → s2.reg q = s.reg q := fun q hq => st.low hms h64 hq
  have hP : opar s2 = opar s := opar_eq_of hlow
  have hstd2 := or_stdPre_of hlow (by rw [st.cat]) st.regOK st.heads hstd
  have hi2 : s2.reg ei = s.reg ei := st.ext hms hei
  have hj2 : s2.reg ej = s.reg ej := st.ext hms hej
  refine (core2_spec L hL h64 hob hei hej hstd2 (by rw [hP]; exact hok2)
    (by rw [hP, hi2]; exact hi) (by rw [hP, hj2]; exact hj) hV hHz).mono
    (fun s' ⟨h1, h2, h3⟩ => mPost_rebase h64 hob hei hej st hm ⟨?_, h2, h3.mono ?_⟩)
    (le_of_eq (by rw [st.cat]))
  · rw [h1, hP, st.cat, hi2, hj2, hw]
  · intro q hq; simp only [locs, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
theorem zB_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {ei ej : Reg} (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s : St NR} {n : ℕ}
    (hstd : StdPre x w n s) (hok2 : OPar2OK n w (opar s)) (hmd : (opar s).md = 1)
    (hi : s.reg ei < (opar s).N) (hj : s.reg ej < (opar s).N)
    (hV : s.reg (lr ob 0) = 0) (hHz : s.reg (lr ob 2) = 0) :
    Terminates x w (zB L ei ej ob) s (mPost x w ob n ei ej s) (c2C x w s.cat.length + 20) := by
  have hR := hstd.2.2.2.1
  have hH := hstd.2.2.2.2.1
  obtain ⟨hWb, _⟩ := wide_b hstd.2.2.2.2.2.2
  have hw1 : 1 < 2 ^ w := by have : 0 < 2 ^ gB n := by positivity
                             omega
  set Bc := c2C x w s.cat.length with hBc
  unfold zB
  refine ((flags_spec h64 hob hei hej hR hH hw1).seq fun s2 ⟨f1, f2, f3, f4, st2⟩ => ?_).mono
    (fun _ h => h) (show 16 + (Bc + 4) ≤ Bc + 20 by omega)
  have hm2 : ∀ r ∈ [lr ob 12, lr ob 13, lr ob 14, lr ob 15], r ∈ locs ob := by simp [locs]
  have hV2 : s2.reg (lr ob 0) = 0 := by
    rw [st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hV]
  have hH2 : s2.reg (lr ob 2) = 0 := by
    rw [st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hHz]
  have C2 : ¬ ((s.reg ei = (opar s).mi ∧ s.reg ej = (opar s).mj) ∨
      (s.reg ei = (opar s).mj ∧ s.reg ej = (opar s).mi)) →
      Terminates x w (core2 L ei ej ob) s2 (mPost x w ob n ei ej s) Bc := fun hnm =>
    core2_after L hL h64 hob hei hej st2 hm2 hstd hok2 hi hj hV2 hH2 (by
      unfold wZ
      rw [if_neg (fun h' => hnm h'.2), if_neg (fun h' => by rw [hmd] at h'; exact absurd h'.1 (by decide))])
  have SK : ((s.reg ei = (opar s).mi ∧ s.reg ej = (opar s).mj) ∨
      (s.reg ei = (opar s).mj ∧ s.reg ej = (opar s).mi)) →
      Terminates x w (.skip : Prog NR) s2 (mPost x w ob n ei ej s) 0 := fun hmt =>
    (t_skip (ob := ob) (B := 0) st2.regOK st2.heads).mono (fun s' ⟨h1, h2⟩ =>
      ⟨by rw [h1, hV2]; unfold wZ; rw [if_pos ⟨hmd, hmt⟩]; simp [entVal],
       by rw [h1, hV2]; positivity, (st2.trans h2).mono (by simp [locs])⟩) le_rfl
  have hZ : ¬ (s.reg ei = (opar s).mi ∧ s.reg ej = (opar s).mj) →
      Terminates x w (Prog.ite (.zero (lr ob 14)) (core2 L ei ej ob)
        (Prog.ite (.zero (lr ob 15)) (core2 L ei ej ob) .skip)) s2 (mPost x w ob n ei ej s)
        (Bc + 2) := by
    intro hn
    apply Terminates.ite (B := Bc + 1)
    · intro hc; simp only [Cond.eval, beq_iff_eq, f3] at hc; simp at hc
      exact (C2 (by rintro (h | h); exact hn h; exact hc h.1)).mono (fun _ h => h) (by omega)
    · intro hc; simp only [Cond.eval, beq_iff_eq, f3] at hc; simp at hc
      apply Terminates.ite (B := Bc)
      · intro hc2; simp only [Cond.eval, beq_iff_eq, f4] at hc2; simp at hc2
        exact C2 (by rintro (h | h); exact hn h; exact hc2 h.2)
      · intro hc2; simp only [Cond.eval, beq_iff_eq, f4] at hc2; simp at hc2
        exact (SK (Or.inr ⟨hc, hc2⟩)).mono (fun _ h => h) (by omega)
  apply Terminates.ite (B := Bc + 3)
  · intro hc; simp only [Cond.eval, beq_iff_eq, f1] at hc; simp at hc
    exact (hZ (fun h => hc h.1)).mono (fun _ h => h) (by omega)
  · intro hc; simp only [Cond.eval, beq_iff_eq, f1] at hc; simp at hc
    apply Terminates.ite (B := Bc + 2)
    · intro hc2; simp only [Cond.eval, beq_iff_eq, f2] at hc2; simp at hc2
      exact hZ (fun h => hc2 h.2)
    · intro hc2; simp only [Cond.eval, beq_iff_eq, f2] at hc2; simp at hc2
      exact (SK (Or.inl ⟨hc, hc2⟩)).mono (fun _ h => h) (by omega)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem iB_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {ei ej : Reg} (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s : St NR} {n : ℕ}
    (hstd : StdPre x w n s) (hok2 : OPar2OK n w (opar s)) (hmd : (opar s).md = 2)
    (hi : s.reg ei < (opar s).N) (hj : s.reg ej < (opar s).N)
    (hV : s.reg (lr ob 0) = 0) (hS0 : s.reg (lr ob 1) = 0) (hHz : s.reg (lr ob 2) = 0) :
    Terminates x w (iB L ei ej ob) s (mPost x w ob n ei ej s) (c2C x w s.cat.length + 20) := by
  have hR := hstd.2.2.2.1
  have hH := hstd.2.2.2.2.1
  obtain ⟨hWb, _⟩ := wide_b hstd.2.2.2.2.2.2
  have hw2 : 2 < 2 ^ w := by have : 0 < 2 ^ gB n := by positivity
                             omega
  set Bc := c2C x w s.cat.length with hBc
  have hB3 : 3 ≤ Bc := by simp only [hBc, c2C]; omega
  unfold iB
  refine ((flags_spec h64 hob hei hej hR hH (by omega)).seq fun s2 ⟨f1, f2, f3, f4, st2⟩ => ?_).mono
    (fun _ h => h) (show 16 + (Bc + 4) ≤ Bc + 20 by omega)
  have hm2 : ∀ r ∈ [lr ob 12, lr ob 13, lr ob 14, lr ob 15], r ∈ locs ob := by simp [locs]
  have hms : ∀ r ∈ [lr ob 12, lr ob 13, lr ob 14, lr ob 15], Scr ob oScr r := by
    simp [lr_scr hob]
  have hV2 : s2.reg (lr ob 0) = 0 := by
    rw [st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hV]
  have hS2 : s2.reg (lr ob 1) = 0 := by
    rw [st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hS0]
  have hH2 : s2.reg (lr ob 2) = 0 := by
    rw [st2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hHz]
  have hi2 : s2.reg ei = s.reg ei := st2.ext hms hei
  have hj2 : s2.reg ej = s.reg ej := st2.ext hms hej
  have C2 : ¬ (s.reg ei = (opar s).mi ∨ s.reg ei = (opar s).mj ∨ s.reg ej = (opar s).mi ∨
      s.reg ej = (opar s).mj) →
      Terminates x w (core2 L ei ej ob) s2 (mPost x w ob n ei ej s) Bc := fun hnm =>
    core2_after L hL h64 hob hei hej st2 hm2 hstd hok2 hi hj hV2 hH2 (by
      unfold wZ
      rw [if_neg (fun h' => by rw [hmd] at h'; exact absurd h'.1 (by decide)),
        if_neg (fun h' => hnm h'.2)])
  have ID : (s.reg ei = (opar s).mi ∨ s.reg ei = (opar s).mj ∨ s.reg ej = (opar s).mi ∨
      s.reg ej = (opar s).mj) →
      Terminates x w (idB ei ej ob) s2 (mPost x w ob n ei ej s) 3 := fun hmt =>
    (idB_spec hob hei hej st2.regOK st2.heads (by omega) hV2).mono (fun s' ⟨h1, h2⟩ => by
      have hS' : s'.reg (lr ob 1) = 0 := by
        rw [h2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hS2]
      have hH' : s'.reg (lr ob 2) = 0 := by
        rw [h2.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hH2]
      have hw : wZ x s.cat n (gN2 n) (gs n) (opar s) (s.reg ei) (s.reg ej) =
          if s.reg ei = s.reg ej then 1 else 0 := by
        unfold wZ
        rw [if_neg (fun h' => by rw [hmd] at h'; exact absurd h'.1 (by decide)),
          if_pos ⟨hmd, hmt⟩]
      refine ⟨?_, ?_, (st2.trans h2).mono (by simp [locs])⟩
      · rw [h1, hS', hH', hi2, hj2, hw]
        by_cases hij : s.reg ei = s.reg ej <;> simp [hij, entVal, sgn]
      · rw [h1]; split_ifs <;> omega) le_rfl
  apply Terminates.ite (B := Bc + 3)
  · intro hc; simp only [Cond.eval, beq_iff_eq, f1] at hc; simp at hc
    apply Terminates.ite (B := Bc + 2)
    · intro hc2; simp only [Cond.eval, beq_iff_eq, f2] at hc2; simp at hc2
      apply Terminates.ite (B := Bc + 1)
      · intro hc3; simp only [Cond.eval, beq_iff_eq, f3] at hc3; simp at hc3
        apply Terminates.ite (B := Bc)
        · intro hc4; simp only [Cond.eval, beq_iff_eq, f4] at hc4; simp at hc4
          exact C2 (by rintro (h | h | h | h) <;> [exact hc h; exact hc3 h; exact hc4 h; exact hc2 h])
        · intro hc4; simp only [Cond.eval, beq_iff_eq, f4] at hc4; simp at hc4
          exact (ID (Or.inr (Or.inr (Or.inl hc4)))).mono (fun _ h => h) (by omega)
      · intro hc3; simp only [Cond.eval, beq_iff_eq, f3] at hc3; simp at hc3
        exact (ID (Or.inr (Or.inl hc3))).mono (fun _ h => h) (by omega)
    · intro hc2; simp only [Cond.eval, beq_iff_eq, f2] at hc2; simp at hc2
      exact (ID (Or.inr (Or.inr (Or.inr hc2)))).mono (fun _ h => h) (by omega)
  · intro hc; simp only [Cond.eval, beq_iff_eq, f1] at hc; simp at hc
    exact (ID (Or.inl hc)).mono (fun _ h => h) (by omega)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem mchk_spec (L : LibOps) (hL : LibOK L) {ob : ℕ} (h64 : 64 ≤ ob) (hob : ob + 24 ≤ NR)
    {ei ej : Reg} (hei : ¬ Scr ob oScr ei) (hej : ¬ Scr ob oScr ej) {s : St NR} {n : ℕ}
    (hstd : StdPre x w n s) (hok2 : OPar2OK n w (opar s))
    (hi : s.reg ei < (opar s).N) (hj : s.reg ej < (opar s).N)
    (hV : s.reg (lr ob 0) = 0) (hS0 : s.reg (lr ob 1) = 0) (hHz : s.reg (lr ob 2) = 0) :
    Terminates x w (mchk L ei ej ob) s (mPost x w ob n ei ej s) (c2C x w s.cat.length + 60) := by
  have hR := hstd.2.2.2.1
  have hH := hstd.2.2.2.2.1
  obtain ⟨hWb, _⟩ := wide_b hstd.2.2.2.2.2.2
  have hw2 : 2 < 2 ^ w := by have : 0 < 2 ^ gB n := by positivity
                             omega
  set Bc := c2C x w s.cat.length with hBc
  unfold mchk
  apply Terminates.ite (B := Bc + 59)
  · intro hc; simp only [Cond.eval, beq_iff_eq] at hc
    have hmd : (opar s).md = 0 := hc
    exact (core2_after L hL h64 hob hei hej (Step.refl (ob := ob) hR hH) (by simp) hstd hok2 hi hj
      hV hHz (by
        unfold wZ
        rw [if_neg (fun h' => by rw [hmd] at h'; exact absurd h'.1 (by decide)),
          if_neg (fun h' => by rw [hmd] at h'; exact absurd h'.1 (by decide))])).mono
      (fun _ h => h) (by omega)
  · intro hc; simp only [Cond.eval, beq_iff_eq] at hc
    have hmd0 : (opar s).md ≠ 0 := by change s.reg RMd ≠ 0; simpa using hc
    have hmd2 : (opar s).md ≤ 2 := hok2.2.2.2.2.1
    refine ((w_setK L hL hob (lr_nlib hob (by norm_num)) 2 hR hH (by omega)).seq
      fun s1 ⟨a1, st1⟩ => ?_).mono (fun _ h => h)
      (show 10 * (Nat.log 2 2 + 2) + (Bc + 21) ≤ Bc + 59 by
        rw [show Nat.log 2 2 = 1 by decide]; omega)
    have hm1 : ∀ r ∈ [lr ob 11], r ∈ locs ob := by simp [locs]
    have hms : ∀ r ∈ [lr ob 11], Scr ob oScr r := by simp [lr_scr hob]
    have hlow : ∀ q : Reg, q.val < 64 → s1.reg q = s.reg q := fun q hq => st1.low hms h64 hq
    have hP : opar s1 = opar s := opar_eq_of hlow
    have hstd1 := or_stdPre_of hlow (by rw [st1.cat]) st1.regOK st1.heads hstd
    have hok1 : OPar2OK n w (opar s1) := by rw [hP]; exact hok2
    have hi1 : s1.reg ei < (opar s1).N := by rw [hP, st1.ext hms hei]; exact hi
    have hj1 : s1.reg ej < (opar s1).N := by rw [hP, st1.ext hms hej]; exact hj
    have v0 : s1.reg (lr ob 0) = 0 := by
      rw [st1.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hV]
    have v1 : s1.reg (lr ob 1) = 0 := by
      rw [st1.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hS0]
    have v2 : s1.reg (lr ob 2) = 0 := by
      rw [st1.reg (by simp [lr_eq_iff hob]) (lr_nlib hob (by norm_num)), hHz]
    have e : s1.reg RMd = (opar s).md := hlow RMd (by decide)
    have e1 : (opar s1).md = (opar s).md := by rw [hP]
    apply Terminates.ite (B := Bc + 20)
    · intro hc2; simp only [Cond.eval, decide_eq_true_eq, a1, e] at hc2
      have hmd1 : (opar s1).md = 1 := by rw [e1]; omega
      exact (zB_spec L hL h64 hob hei hej hstd1 hok1 hmd1 hi1 hj1 v0 v2).mono
        (fun s' h => mPost_rebase h64 hob hei hej st1 hm1 h) (le_of_eq (by rw [st1.cat]))
    · intro hc2; simp only [Cond.eval, decide_eq_false_iff_not, not_lt, a1, e] at hc2
      have hmd1 : (opar s1).md = 2 := by rw [e1]; omega
      exact (iB_spec L hL h64 hob hei hej hstd1 hok1 hmd1 hi1 hj1 v0 v1 v2).mono
        (fun s' h => mPost_rebase h64 hob hei hej st1 hm1 h) (le_of_eq (by rw [st1.cat]))
theorem ent2_ok (L : LibOps) (hL : LibOK L) : ∀ (x : List Bool) (w n : ℕ) (s0 : St NR),
    StdPre x w n s0 → OPar2OK n w (opar s0) →
    EntOK x w (ent2 L) oScr (OInv n s0) (opar s0).N (wZ x s0.cat n (gN2 n) (gs n) (opar s0))
      (entCost x.length s0.cat.length w) := by
  intro x w n s0 hstd hok ei ej osg omag osh ob s hob h64 _ hext hnd hinv hR hH hi hj
  have hob' : ob + 24 ≤ NR := hob
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hext
  obtain ⟨xei, xej, xsg, xmg, xsh⟩ := hext
  have d12 : osg ≠ omag := fun h => by subst h; simp at hnd
  have d13 : osg ≠ osh := fun h => by subst h; simp at hnd
  have d23 : omag ≠ osh := fun h => by subst h; simp at hnd
  obtain ⟨hlow, hlen, hcat⟩ := hinv
  have hstdS : StdPre x w n s := or_stdPre_of hlow hlen hR hH hstd
  have hoparS : opar s = opar s0 := opar_eq_of hlow
  unfold ent2
  refine ((orPrelude_spec (x := x) (w := w) hob' hR hH).seq fun s1 ⟨v1, g1, h1', st1⟩ =>
    (((mchk_spec (x := x) (w := w) L hL h64 hob' xei xej (n := n) ?_ ?_ ?_ ?_ v1 g1 h1').seq
      fun s2 ⟨z1, z3, st2⟩ =>
    (outB_spec (x := x) (w := w) hob' xsg xmg xsh d12 d13 d23 st2.regOK st2.heads).mono
      (fun s3 ⟨o1, o2, o3, st3⟩ => ?_) le_rfl).mono (fun s h => h)
      (show _ ≤ c2C x w s.cat.length + 63 by rw [st1.cat]))).mono
      (fun s h => h) ?_
  · exact or_stdPre_of (fun q hq => (st1.low (by simp [lr_scr hob']) h64 hq).trans (hlow q hq))
      (by rw [st1.cat, hlen]) st1.regOK st1.heads hstd
  · rw [opar_eq_of (fun q hq => st1.low (by simp [lr_scr hob']) h64 hq), hoparS]; exact hok
  · rw [opar_eq_of (fun q hq => st1.low (by simp [lr_scr hob']) h64 hq), hoparS,
      st1.ext (by simp [lr_scr hob']) xei]; exact hi
  · rw [opar_eq_of (fun q hq => st1.low (by simp [lr_scr hob']) h64 hq), hoparS,
      st1.ext (by simp [lr_scr hob']) xej]; exact hj
  · have hC : s.cat.length = s0.cat.length := hlen
    have hLC : x.length ≤ s0.cat.length := L_le_C hstd
    rw [hC]
    unfold entCost c2C
    omega
  · have m1 : ∀ r ∈ [lr ob 0, lr ob 1, lr ob 2], Scr ob oScr r := by simp [lr_scr hob']
    have hop1 : opar s1 = opar s0 := by
      rw [opar_eq_of (fun q hq => st1.low m1 h64 hq), hoparS]
    have hc1 : s1.cat = s.cat := st1.cat
    have hi1 : s1.reg ei = s.reg ei := st1.ext m1 xei
    have hj1 : s1.reg ej = s.reg ej := st1.ext m1 xej
    refine ⟨?_, ⟨fun q hq => ?_, ?_, ?_⟩, st3.regOK, st3.heads, ?_⟩
    · rw [o1, o2, o3, z1, hop1, hc1, hi1, hj1]
      exact wZ_congr hok (fun k hk => (hcat k hk)) hi hj
    · simp only [not_or] at hq
      obtain ⟨q1, q2, q3, q4⟩ := hq
      have hl := locs_scr hob'
      rw [st3.reg (by simp [q1, q2, q3]) (ext_nlib q4), st2.ext hl q4, st1.ext m1 q4]
    · rw [st3.cat, st2.cat, st1.cat]
    · rw [st3.2.2.1, st2.2.2.1, st1.2.2.1]
    · rw [o2]; exact z3
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
theorem oracleOK (L : LibOps) (hL : LibOK L) : OracleOK (ent1 L) (ent2 L) :=
  ⟨ent1_ok L hL, ent2_ok L hL⟩
end CatalyticMatching.Impl
end


