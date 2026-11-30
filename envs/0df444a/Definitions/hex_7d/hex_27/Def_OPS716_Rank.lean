-- Prove2me | Definitions.hex_7d.hex_27.Def_OPS716_Rank
-- name    : OPS716_Rank
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:10:10.157225+00:00
-- url     : https://prove2.me/theorems/7d27b5ae-2947-59df-8036-e255fe7d75fb
-- title:
--   Rank-minor program: rank, invertible ordered minor, inverse and determinant in O(m^(ω-1) max(m,c))
-- statement:
--   Library unit for the proof of Theorem 1.1 of *Fast Odd Permutation Sums in Characteristic Two*. It defines and verifies the rank-minor program: given an $m\times c$ matrix $A$ in memory with $m=2^h$ rows, it returns the rank $r$ of $A$, increasing-position lists of $r$ rows and $r$ columns whose minor $A[\mathrm{rows},\mathrm{cols}]$ is invertible, the inverse of that minor and its determinant, such that every row of $A$ is a linear combination of the selected rows.
--
--   The algorithm is the row-halving recursion with Schur-complement merging: the two halves are processed recursively, and the second half is reduced by the first half's minor through block-inverse updates computed with rectangular products. The recursion is run with an explicit stack and level-indexed scratch memory. Its cost is at most $K\,m^{\omega-1}\max(m,c)$ for an explicit constant $K$, where $\omega>2$ is the exponent of the supplied multiplier.
-- source:
--   Fast Odd Permutation Sums in Characteristic Two (mission 716 paper), Sections 3-4 and Theorem 1.1

import Definitions.hex_31.hex_c7.Def_OPS716_CoreR
import Definitions.hex_6f.hex_1b.Def_OPS716_Math

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

inductive AE where
  | lit : ℕ → AE
  | cv : AE
  | rd : ℕ → AE → AE
  | add : AE → AE → AE
  | sub : AE → AE → AE
  | mul : AE → AE → AE
  | eq : AE → AE → AE
  | lt : AE → AE → AE

def AE.ie (wc : ℕ) : AE → IndexExpr
  | .lit v => .literal v
  | .cv => IE.ri (.literal wc) (.literal 0)
  | .rd κ i => IE.ri (.literal κ) (i.ie wc)
  | .add a b => .add (a.ie wc) (b.ie wc)
  | .sub a b => .sub (a.ie wc) (b.ie wc)
  | .mul a b => .mul (a.ie wc) (b.ie wc)
  | .eq a b => .equal (a.ie wc) (b.ie wc)
  | .lt a b => .less (a.ie wc) (b.ie wc)

def AE.ev (r : ℕ → ℕ) (j : ℕ) : AE → ℕ
  | .lit v => v
  | .cv => j
  | .rd κ i => r (iaddr κ (i.ev r j))
  | .add a b => a.ev r j + b.ev r j
  | .sub a b => a.ev r j - b.ev r j
  | .mul a b => a.ev r j * b.ev r j
  | .eq a b => if a.ev r j = b.ev r j then 1 else 0
  | .lt a b => if a.ev r j < b.ev r j then 1 else 0

@[simp] theorem AE.ev_lit (r : ℕ → ℕ) (j v : ℕ) : (AE.lit v).ev r j = v := rfl
@[simp] theorem AE.ev_cv (r : ℕ → ℕ) (j : ℕ) : AE.cv.ev r j = j := rfl
@[simp] theorem AE.ev_add (r : ℕ → ℕ) (j : ℕ) (a b : AE) : (AE.add a b).ev r j = a.ev r j + b.ev r j := rfl
@[simp] theorem AE.ev_sub (r : ℕ → ℕ) (j : ℕ) (a b : AE) : (AE.sub a b).ev r j = a.ev r j - b.ev r j := rfl
@[simp] theorem AE.ev_mul (r : ℕ → ℕ) (j : ℕ) (a b : AE) : (AE.mul a b).ev r j = a.ev r j * b.ev r j := rfl
@[simp] theorem AE.ev_eq (r : ℕ → ℕ) (j : ℕ) (a b : AE) :
    (AE.eq a b).ev r j = if a.ev r j = b.ev r j then 1 else 0 := rfl
@[simp] theorem AE.ev_lt (r : ℕ → ℕ) (j : ℕ) (a b : AE) :
    (AE.lt a b).ev r j = if a.ev r j < b.ev r j then 1 else 0 := rfl
@[simp] theorem AE.ev_rd {F : Type*} (s : MachineState F) (j κ : ℕ) (i : AE) :
    (AE.rd κ i).ev s.indices j = arr s κ (i.ev s.indices j) := rfl

theorem AE.eval_ie (n : ℕ) (r : ℕ → ℕ) (wc : ℕ) (e : AE) :
    (e.ie wc).eval n r = e.ev r (r (iaddr wc 0)) := by
  induction e with
  | lit v => rfl
  | cv => simp [AE.ie, AE.ev, IndexExpr.eval]
  | rd κ i ih => simp [AE.ie, AE.ev, ih, IndexExpr.eval]
  | add a b iha ihb => simp [AE.ie, AE.ev, iha, ihb, IndexExpr.eval]
  | sub a b iha ihb => simp [AE.ie, AE.ev, iha, ihb, IndexExpr.eval]
  | mul a b iha ihb => simp [AE.ie, AE.ev, iha, ihb, IndexExpr.eval]
  | eq a b iha ihb => simp [AE.ie, AE.ev, iha, ihb, IndexExpr.eval]
  | lt a b iha ihb => simp [AE.ie, AE.ev, iha, ihb, IndexExpr.eval]

theorem AE.eval_ie_s {F : Type*} (n : ℕ) (s : MachineState F) (wc : ℕ) (e : AE) :
    (e.ie wc).eval n s.indices = e.ev s.indices (arr s wc 0) := AE.eval_ie n s.indices wc e

def AE.ok (P : ℕ → Prop) : AE → Prop
  | .lit _ => True
  | .cv => True
  | .rd κ i => P κ ∧ i.ok P
  | .add a b => a.ok P ∧ b.ok P
  | .sub a b => a.ok P ∧ b.ok P
  | .mul a b => a.ok P ∧ b.ok P
  | .eq a b => a.ok P ∧ b.ok P
  | .lt a b => a.ok P ∧ b.ok P

theorem AE.ev_congr {P : ℕ → Prop} {r r' : ℕ → ℕ} (h : ∀ κ, P κ → ∀ i, r (iaddr κ i) = r' (iaddr κ i))
    (j : ℕ) : ∀ e : AE, e.ok P → e.ev r j = e.ev r' j
  | .lit _, _ => rfl
  | .cv, _ => rfl
  | .rd κ i, ⟨hκ, hi⟩ => by simp only [AE.ev]; rw [AE.ev_congr h j i hi]; exact h κ hκ _
  | .add a b, ⟨ha, hb⟩ => by simp only [AE.ev]; rw [AE.ev_congr h j a ha, AE.ev_congr h j b hb]
  | .sub a b, ⟨ha, hb⟩ => by simp only [AE.ev]; rw [AE.ev_congr h j a ha, AE.ev_congr h j b hb]
  | .mul a b, ⟨ha, hb⟩ => by simp only [AE.ev]; rw [AE.ev_congr h j a ha, AE.ev_congr h j b hb]
  | .eq a b, ⟨ha, hb⟩ => by simp only [AE.ev]; rw [AE.ev_congr h j a ha, AE.ev_congr h j b hb]
  | .lt a b, ⟨ha, hb⟩ => by simp only [AE.ev]; rw [AE.ev_congr h j a ha, AE.ev_congr h j b hb]

theorem AE.ev_congr_s {F : Type*} {P : ℕ → Prop} {s t : MachineState F}
    (h : ∀ κ, P κ → ∀ i, arr t κ i = arr s κ i) (j : ℕ) (e : AE) (he : e.ok P) :
    e.ev t.indices j = e.ev s.indices j := AE.ev_congr h j e he

theorem AE.stab {P K : ℕ → Prop} (hK : ∀ κ, P κ → ¬ K κ) {wc : ℕ} (hwc : ¬ K wc) {n : ℕ}
    {r0 : ℕ → ℕ} (e : AE) (he : e.ok P) : Stab K n r0 (e.ie wc) := by
  intro r hr
  rw [AE.eval_ie, AE.eval_ie]
  have hw : r (iaddr wc 0) = r0 (iaddr wc 0) := hr _ (fun κ i hκ heq => by
    rw [iaddr_inj] at heq; obtain ⟨rfl, -⟩ := heq; exact hwc hκ)
  rw [hw]
  exact AE.ev_congr (fun κ hκ i => hr _ (fun κ' i' hκ' heq => by
    rw [iaddr_inj] at heq; obtain ⟨rfl, -⟩ := heq; exact hK _ hκ hκ')) _ e he

theorem AE.stabL {P K : ℕ → Prop} (hK : ∀ κ, P κ → ¬ K κ) {wc : ℕ} (hwc : ¬ K wc) {n : ℕ}
    {r0 : ℕ → ℕ} (l : List AE) (hl : ∀ e ∈ l, e.ok P) : ∀ e ∈ l.map (AE.ie wc), Stab K n r0 e := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact AE.stab hK hwc e' (hl e' he')

section
variable {F : Type*} [Zero F]

structure WIn (AF : ℕ → ℕ → ℕ → Prop) (AI : ℕ → ℕ → Prop) (s t : MachineState F) : Prop where
  f : ∀ κ i j, ¬ AF κ i j → mat t κ i j = mat s κ i j
  i : ∀ κ i, ¬ AI κ i → arr t κ i = arr s κ i
  out : t.outputs = s.outputs
  fresh : Fresh s → Fresh t
  ctr : arr s KCTR 0 ≤ arr t KCTR 0

theorem WIn.refl (AF : ℕ → ℕ → ℕ → Prop) (AI : ℕ → ℕ → Prop) (s : MachineState F) : WIn AF AI s s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, id, le_rfl⟩

theorem WIn.trans {AF : ℕ → ℕ → ℕ → Prop} {AI : ℕ → ℕ → Prop} {s t u : MachineState F}
    (h1 : WIn AF AI s t) (h2 : WIn AF AI t u) : WIn AF AI s u :=
  ⟨fun κ i j h => (h2.f κ i j h).trans (h1.f κ i j h), fun κ i h => (h2.i κ i h).trans (h1.i κ i h),
   h2.out.trans h1.out, fun h => h2.fresh (h1.fresh h), le_trans h1.ctr h2.ctr⟩

theorem WIn.mono {AF AF' : ℕ → ℕ → ℕ → Prop} {AI AI' : ℕ → ℕ → Prop} {s t : MachineState F}
    (h : WIn AF AI s t) (hF : ∀ κ i j, AF κ i j → AF' κ i j) (hI : ∀ κ i, AI κ i → AI' κ i) :
    WIn AF' AI' s t :=
  ⟨fun κ i j h' => h.f κ i j (fun h'' => h' (hF _ _ _ h'')),
   fun κ i h' => h.i κ i (fun h'' => h' (hI _ _ h'')), h.out, h.fresh, h.ctr⟩

theorem WIn.of_eff {AF : ℕ → ℕ → ℕ → Prop} {AI : ℕ → ℕ → Prop} {KF KI : ℕ → Prop}
    {s t : MachineState F} (h : Eff KF KI s t)
    (hF : ∀ κ i j, KF κ → ¬ AF κ i j → mat t κ i j = mat s κ i j)
    (hI : ∀ κ, KI κ → ∀ i, AI κ i) : WIn AF AI s t :=
  ⟨fun κ i j hn => by
    by_cases hk : KF κ
    · exact hF κ i j hk hn
    · exact h.frF κ hk i j,
   fun κ i hn => h.frI κ (fun hk => hn (hI κ hk i)) i, h.out, h.fresh, h.ctr⟩

theorem WIn.of_eff' {AF : ℕ → ℕ → ℕ → Prop} {AI : ℕ → ℕ → Prop} {KF KI : ℕ → Prop}
    {s t : MachineState F} (h : Eff KF KI s t)
    (hF : ∀ κ, KF κ → ∀ i j, AF κ i j) (hI : ∀ κ, KI κ → ∀ i, AI κ i) : WIn AF AI s t :=
  WIn.of_eff h (fun κ i j hk hn => absurd (hF κ hk i j) hn) hI

theorem WIn.to_eff {AF : ℕ → ℕ → ℕ → Prop} {AI : ℕ → ℕ → Prop} {KF KI : ℕ → Prop}
    {s t : MachineState F} (h : WIn AF AI s t)
    (hF : ∀ κ i j, AF κ i j → KF κ) (hI : ∀ κ i, AI κ i → KI κ) : Eff KF KI s t :=
  ⟨fun κ hk i j => h.f κ i j (fun h' => hk (hF _ _ _ h')),
   fun κ hk i => h.i κ i (fun h' => hk (hI _ _ h')), h.out, h.fresh, h.ctr⟩

theorem keepF {KF KI : ℕ → Prop} {s t : MachineState F} (h : Eff KF KI s t) {κ : ℕ} (hκ : ¬ KF κ) :
    ∀ i j, mat t κ i j = mat s κ i j := h.frF κ hκ
theorem keepI {KF KI : ℕ → Prop} {s t : MachineState F} (h : Eff KF KI s t) {κ : ℕ} (hκ : ¬ KI κ) :
    ∀ i, arr t κ i = arr s κ i := h.frI κ hκ

end

noncomputable def fb (ω : ℝ) (a b c : ℕ) : ℝ :=
  ((a * b * c : ℕ) : ℝ) * ((min (min a b) c : ℕ) : ℝ) ^ (ω - 3)

theorem fb_nonneg (ω : ℝ) (a b c : ℕ) : 0 ≤ fb ω a b c := by
  unfold fb; positivity

theorem fb_le {ω : ℝ} (hω : 2 < ω) {a b c m W : ℕ} (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ W)
    (hmW : m ≤ W) : fb ω a b c ≤ (m : ℝ) ^ (ω - 1) * W := by
  unfold fb
  set μ := min (min a b) c with hμ
  by_cases h0 : μ = 0
  · have : a * b * c = 0 := by
      rcases Nat.eq_zero_or_pos a with h | h
      · simp [h]
      rcases Nat.eq_zero_or_pos b with h' | h'
      · simp [h']
      have : c = 0 := by omega
      simp [this]
    rw [this]; simp; positivity
  have hμ1 : (1 : ℝ) ≤ μ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have hμpos : (0 : ℝ) < μ := by linarith
  have hμm : μ ≤ m := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) ha)
  have hkey : (μ : ℝ) * (μ : ℝ) ^ (ω - 3) = (μ : ℝ) ^ (ω - 2) := by
    rw [show ω - 2 = 1 + (ω - 3) by ring, Real.rpow_add hμpos, Real.rpow_one]
  have hpow : (μ : ℝ) ^ (ω - 2) ≤ (m : ℝ) ^ (ω - 2) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hμm) (by linarith)
  have hm1 : (m : ℝ) ^ (ω - 1) = (m : ℝ) ^ (ω - 2) * m := by
    by_cases hm : m = 0
    · subst hm; simp; rw [Real.zero_rpow (by linarith)]
    · rw [show ω - 1 = (ω - 2) + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
  have hmp : (0 : ℝ) ≤ (m : ℝ) ^ (ω - 2) := by positivity
  have haR : (a : ℝ) ≤ m := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ m := by exact_mod_cast hb
  have hcR : (c : ℝ) ≤ W := by exact_mod_cast hc
  have hmWR : (m : ℝ) ≤ W := by exact_mod_cast hmW
  push_cast
  rw [hm1]
  rcases (show μ = a ∨ μ = b ∨ μ = c by omega) with h | h | h
  · calc (a : ℝ) * b * c * (μ : ℝ) ^ (ω - 3) = ((μ : ℝ) * (μ : ℝ) ^ (ω - 3)) * b * c := by rw [h]; ring
      _ = (μ : ℝ) ^ (ω - 2) * b * c := by rw [hkey]
      _ ≤ (m : ℝ) ^ (ω - 2) * m * W := by gcongr
  · calc (a : ℝ) * b * c * (μ : ℝ) ^ (ω - 3) = ((μ : ℝ) * (μ : ℝ) ^ (ω - 3)) * a * c := by rw [h]; ring
      _ = (μ : ℝ) ^ (ω - 2) * a * c := by rw [hkey]
      _ ≤ (m : ℝ) ^ (ω - 2) * m * W := by gcongr
  · have hcm : (c : ℝ) ≤ m := by rw [← h]; exact_mod_cast hμm
    calc (a : ℝ) * b * c * (μ : ℝ) ^ (ω - 3) = ((μ : ℝ) * (μ : ℝ) ^ (ω - 3)) * a * b := by rw [h]; ring
      _ = (μ : ℝ) ^ (ω - 2) * a * b := by rw [hkey]
      _ ≤ (m : ℝ) ^ (ω - 2) * m * m := by gcongr
      _ ≤ (m : ℝ) ^ (ω - 2) * m * W := by gcongr

theorem lin_le {ω : ℝ} (hω : 2 < ω) {a b m W : ℕ} (ha : a ≤ m) (hb : b ≤ W) :
    ((a * b : ℕ) : ℝ) ≤ (m : ℝ) ^ (ω - 1) * W := by
  push_cast
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; have : a = 0 := by omega
    subst this; simp; positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have : (m : ℝ) ≤ (m : ℝ) ^ (ω - 1) := by
    calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ (ω - 1) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have haR : (a : ℝ) ≤ m := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ W := by exact_mod_cast hb
  calc (a : ℝ) * b ≤ m * W := by gcongr
    _ ≤ (m : ℝ) ^ (ω - 1) * W := by gcongr

theorem RMValid.congr {F : Type*} [Field F] {A A' : ℕ → ℕ → F} {m c : ℕ} {R R' : RMRes F}
    (h : RMValid A m c R) (hA : ∀ i < m, ∀ j < c, A' i j = A i j) (hr : R'.r = R.r)
    (hrows : ∀ a < R.r, R'.rows a = R.rows a) (hcols : ∀ a < R.r, R'.cols a = R.cols a)
    (hinv : ∀ a < R.r, ∀ b < R.r, R'.inv a b = R.inv a b) (hdet : R'.det = R.det) :
    RMValid A' m c R' := by
  obtain ⟨r', rows', cols', inv', det'⟩ := R'
  simp only at hr hrows hcols hinv hdet
  subst hr hdet
  have hrl := h.rows_lt
  have hcl := h.cols_lt
  refine ⟨h.r_le_m, h.r_le_c, fun a ha => by simp only; rw [hrows a ha]; exact hrl a ha,
    fun a ha => by simp only; rw [hcols a ha]; exact hcl a ha,
    fun a ha b hb heq => h.rows_inj a ha b hb (by simp only at heq; rwa [hrows a ha, hrows b hb] at heq),
    fun a ha b hb heq => h.cols_inj a ha b hb (by simp only at heq; rwa [hcols a ha, hcols b hb] at heq),
    fun a ha b hb => ?_, fun a ha b hb => ?_, ?_, fun i hi => ?_⟩
  · simp only
    rw [← h.mul_inv a ha b hb]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [hrows a ha, hcols k hk', hinv k hk' b hb, hA _ (hrl a ha) _ (hcl k hk')]
  · simp only
    rw [← h.inv_mul a ha b hb]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    rw [hrows k hk', hcols b hb, hinv a ha k hk', hA _ (hrl k hk') _ (hcl b hb)]
  · simp only
    rw [← h.det_eq]
    congr 1
    funext a b
    rw [hrows a a.2, hcols b b.2, hA _ (hrl a a.2) _ (hcl b b.2)]
  · obtain ⟨coef, hcoef⟩ := h.span i hi
    refine ⟨coef, fun j hj => ?_⟩
    simp only
    rw [hA i hi j hj, hcoef j hj]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have ha' := Finset.mem_range.mp ha
    rw [hrows a ha', hA _ (hrl a ha') j hj]

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

def setI (wc κ : ℕ) (d v : AE) : AlgebraicProgram F := .setIndex (IE.ia (.literal κ) (d.ie wc)) (v.ie wc)

theorem runs_setI' (wc κ : ℕ) (d v : AE) (s : MachineState F) :
    Runs n inp (setI wc κ d v) s
      (setArr s κ (d.ev s.indices (arr s wc 0)) (v.ev s.indices (arr s wc 0))) := by
  have := runs_setI (n := n) (inp := inp) (.literal κ) (d.ie wc) (v.ie wc) s
  simp only [AE.eval_ie_s, IndexExpr.eval] at this
  exact this

theorem genLoop_spec (wc κd : ℕ) (len : IndexExpr) (d v : AE) (s : MachineState F) (P : ℕ → Prop)
    (hP : ∀ κ, P κ → κ ≠ κd ∧ κ ≠ wc) (hd : d.ok P) (hv : v.ok P) (hwd : wc ≠ κd)
    (hwC : wc ≠ KCTR) (hdC : κd ≠ KCTR)
    (hinj : ∀ j < len.eval n s.indices, ∀ j' < len.eval n s.indices,
      d.ev s.indices j = d.ev s.indices j' → j = j') :
    ∃ t, Runs n inp (forLoop wc len (setI wc κd d v)) s t ∧
      (∀ j < len.eval n s.indices, arr t κd (d.ev s.indices j) = v.ev s.indices j) ∧
      (∀ i, (∀ j < len.eval n s.indices, d.ev s.indices j ≠ i) → arr t κd i = arr s κd i) ∧
      Eff (fun _ => False) (fun κ => κ = κd ∨ κ = wc) s t ∧ t.cost = s.cost := by
  set L := len.eval n s.indices
  let Inv : ℕ → MachineState F → Prop := fun k u =>
    Eff (fun _ => False) (fun κ => κ = κd ∨ κ = wc) s u ∧ u.cost = s.cost ∧
    (∀ j < k, arr u κd (d.ev s.indices j) = v.ev s.indices j) ∧
    (∀ i, (∀ j < k, d.ev s.indices j ≠ i) → arr u κd i = arr s κd i)
  have hstab : ∀ k u x y, Inv k u → Inv k (setArr u wc x y) := by
    intro k u x y ⟨h1, h2, h3, h4⟩
    refine ⟨(h1.trans (Eff.setArr u wc x y hwC)).mono (fun _ h => by tauto) (fun κ h => by tauto),
      by simpa using h2, fun j hj => ?_, fun i hi => ?_⟩
    · simp only [arr_setArr]; rw [if_neg (fun h => hwd h.1.symm)]; exact h3 j hj
    · simp only [arr_setArr]; rw [if_neg (fun h => hwd h.1.symm)]; exact h4 i hi
  have h0 : Inv 0 s := ⟨(Eff.refl s).mono (fun _ h => h) (fun _ h => h.elim), rfl,
    fun j hj => absurd hj (Nat.not_lt_zero _), fun i _ => rfl⟩
  obtain ⟨t, ht, hI⟩ := for1_gen (n := n) (inp := inp) wc len (setI wc κd d v) s Inv hstab h0 (by
    intro k hk u ⟨h1, h2, h3, h4⟩ hu0 hu1
    have hag : ∀ κ, P κ → ∀ i, arr u κ i = arr s κ i := fun κ hκ i =>
      h1.frI κ (fun h => by rcases h with h | h <;> [exact (hP κ hκ).1 h; exact (hP κ hκ).2 h]) i
    have hD : d.ev u.indices k = d.ev s.indices k := AE.ev_congr_s hag k d hd
    have hV : v.ev u.indices k = v.ev s.indices k := AE.ev_congr_s hag k v hv
    refine ⟨_, runs_setI' wc κd d v u, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact (h1.trans (Eff.setArr u κd _ _ hdC)).mono (fun _ h => by tauto) (fun κ h => by tauto)
    · simpa using h2
    · intro j hj
      simp only [arr_setArr, hu0, hD, hV]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [if_neg (fun h => by have := hinj j (by omega) k hk h.2; omega)]; exact h3 j hj
      · simp
    · intro i hi
      simp only [arr_setArr, hu0, hD]
      rw [if_neg (fun h => hi k (Nat.lt_succ_self k) h.2.symm)]
      exact h4 i (fun j hj => hi j (by omega))
    · simp only [arr_setArr]; rw [if_neg (fun h => hwd h.1)]; exact hu0
    · simp only [arr_setArr]; rw [if_neg (fun h => hwd h.1)]; exact hu1)
  exact ⟨t, ht, hI.2.2.1, hI.2.2.2, hI.1, hI.2.1⟩

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

@[simp] def KLV (w : ℕ) : ℕ := w
@[simp] def KH (w : ℕ) : ℕ := w + 1
@[simp] def KBIG (w : ℕ) : ℕ := w + 2
@[simp] def KPH (w : ℕ) : ℕ := w + 3
@[simp] def KSIDE (w : ℕ) : ℕ := w + 4
@[simp] def KC (w : ℕ) : ℕ := w + 5
@[simp] def KR (w : ℕ) : ℕ := w + 6
@[simp] def KROWS (w : ℕ) : ℕ := w + 7
@[simp] def KCOLS (w : ℕ) : ℕ := w + 8
@[simp] def KCOMP (w : ℕ) : ℕ := w + 9
@[simp] def KPOW (w : ℕ) : ℕ := w + 10
@[simp] def KC0 (w : ℕ) : ℕ := w + 11
@[simp] def KCC (w : ℕ) : ℕ := w + 12
@[simp] def KFOUND (w : ℕ) : ℕ := w + 13
@[simp] def KPOS (w : ℕ) : ℕ := w + 14
@[simp] def KFLAG (w : ℕ) : ℕ := w + 15
@[simp] def KCNT (w : ℕ) : ℕ := w + 16
@[simp] def KMARK (w : ℕ) : ℕ := w + 17
@[simp] def KSC (w : ℕ) : ℕ := w + 18
@[simp] def KJ (w : ℕ) : ℕ := w + 20
@[simp] def WS (w : ℕ) : ℕ := w + 40
@[simp] def WR (w : ℕ) : ℕ := w + 100

@[simp] def FIN (sf : ℕ) : ℕ := sf
@[simp] def FINV (sf : ℕ) : ℕ := sf + 1
@[simp] def FDET (sf : ℕ) : ℕ := sf + 2
@[simp] def FX (sf : ℕ) : ℕ := sf + 3
@[simp] def TT (sf k : ℕ) : ℕ := sf + 10 + k
@[simp] def SR (sf : ℕ) : ℕ := sf + 100

def I (w : ℕ) (e : AE) : IndexExpr := e.ie (KJ w)

def Kl (w k : ℕ) : IndexExpr := I w (.lit k)

def eLV (w : ℕ) : AE := .rd (KLV w) (.lit 0)
def eB (w : ℕ) : AE := .rd (KBIG w) (.lit 0)
def eL (w : ℕ) : AE := .sub (eLV w) (.lit 1)
def eM (w : ℕ) : AE := .rd (KPOW w) (eL w)
def eCL (w : ℕ) : AE := .rd (KC w) (eLV w)
def eLB (w : ℕ) : AE := .mul (eLV w) (eB w)
def eL0B (w : ℕ) : AE := .mul (eL w) (eB w)
def eQl (w : ℕ) : AE := .mul (.lit 2) (eL w)
def eQr (w : ℕ) : AE := .add (.mul (.lit 2) (eL w)) (.lit 1)
def eQ (w : ℕ) : AE := .add (.mul (.lit 2) (eLV w)) (.rd (KSIDE w) (eLV w))
def eQlB (w : ℕ) : AE := .mul (eQl w) (eB w)
def eQrB (w : ℕ) : AE := .mul (eQr w) (eB w)
def eQB (w : ℕ) : AE := .mul (eQ w) (eB w)
def eR1 (w : ℕ) : AE := .rd (KR w) (eQl w)
def eR2 (w : ℕ) : AE := .rd (KR w) (eQr w)
def eCNT (w : ℕ) : AE := .rd (KCNT w) (.lit 0)

section
variable {F : Type*} [Field F] [DecidableEq F]

def seqs : List (AlgebraicProgram F) → AlgebraicProgram F
  | [] => .skip
  | [p] => p
  | p :: ps => .sequence p (seqs ps)

def sI (w κ : ℕ) (d v : AE) : AlgebraicProgram F := setI (KJ w) κ d v

def ph0 (w sf : ℕ) : AlgebraicProgram F := seqs [
  mcopy (WS w) (Kl w (TT sf 0)) (Kl w (FIN sf)) (I w (eM w)) (I w (eCL w)) (Kl w 0) (Kl w 0) (I w (eLB w)) (Kl w 0),
  mcopy (WS w) (Kl w (FIN sf)) (Kl w (TT sf 0)) (I w (eM w)) (I w (eCL w)) (I w (eL0B w)) (Kl w 0) (Kl w 0) (Kl w 0),
  sI w (KC w) (eL w) (eCL w),
  sI w (KPH w) (eLV w) (.lit 1),
  sI w (KSIDE w) (eL w) (.lit 0),
  sI w (KPH w) (eL w) (.lit 0),
  sI w (KLV w) (.lit 0) (eL w)]

def leafScan (w sf : ℕ) : AlgebraicProgram F :=
  forLoop (KJ w) (I w (.rd (KC w) (.lit 0)))
    (.sequence (.zeroTest (IE.ia (Kl w (KFLAG w)) (Kl w 0)) (IE.fa (Kl w (FIN sf)) (Kl w 0) (I w .cv)))
      (.branch (I w (.eq (.rd (KFLAG w) (.lit 0)) (.lit 0)))
        (.sequence (sI w (KFOUND w) (.lit 0) (.lit 1)) (sI w (KPOS w) (.lit 0) .cv)) .skip))

def eS0 (w : ℕ) : AE := .rd (KSIDE w) (.lit 0)
def ePOS (w : ℕ) : AE := .rd (KPOS w) (.lit 0)

def leafFound (w sf : ℕ) : AlgebraicProgram F := seqs [
  sI w (KR w) (eS0 w) (.lit 1),
  sI w (KROWS w) (.mul (eS0 w) (eB w)) (.lit 0),
  sI w (KCOLS w) (.mul (eS0 w) (eB w)) (ePOS w),
  .inverse (IE.fa (Kl w (FINV sf)) (I w (.mul (eS0 w) (eB w))) (Kl w 0)) (IE.fa (Kl w (FIN sf)) (Kl w 0) (I w (ePOS w))),
  .copy (IE.fa (Kl w (FDET sf)) (I w (eS0 w)) (Kl w 0)) (IE.fa (Kl w (FIN sf)) (Kl w 0) (I w (ePOS w)))]

def leafNone (w sf : ℕ) : AlgebraicProgram F := seqs [
  sI w (KR w) (eS0 w) (.lit 0),
  .constant (IE.fa (Kl w (FDET sf)) (I w (eS0 w)) (Kl w 0)) 1]

def leaf (w sf : ℕ) : AlgebraicProgram F := seqs [
  sI w (KFOUND w) (.lit 0) (.lit 0),
  leafScan w sf,
  .branch (I w (.rd (KFOUND w) (.lit 0))) (leafFound w sf) (leafNone w sf),
  sI w (KLV w) (.lit 0) (.lit 1)]

def ph1idx (w : ℕ) : AlgebraicProgram F := seqs [
  forLoop (KJ w) (I w (eCL w)) (sI w (KMARK w) .cv (.lit 0)),
  forLoop (KJ w) (I w (eR1 w)) (sI w (KMARK w) (.rd (KCOLS w) (.add (eQlB w) .cv)) (.lit 1)),
  sI w (KCNT w) (.lit 0) (.lit 0),
  forLoop (KJ w) (I w (eCL w))
    (.branch (I w (.eq (.rd (KMARK w) .cv) (.lit 0)))
      (.sequence (sI w (KCOMP w) (.add (eLB w) (eCNT w)) .cv)
        (sI w (KCNT w) (.lit 0) (.add (eCNT w) (.lit 1)))) .skip)]

noncomputable def ph1fld (M : AlgebraicProgram F) (nₘ w sf : ℕ) : AlgebraicProgram F := seqs [
  mcopy (WS w) (Kl w (TT sf 0)) (Kl w (FIN sf)) (I w (eM w)) (I w (eCL w)) (Kl w 0) (Kl w 0) (I w (.add (eLB w) (eM w))) (Kl w 0),
  mselC (WS w) (Kl w (TT sf 1)) (Kl w (TT sf 0)) (Kl w (KCOLS w)) (I w (eM w)) (I w (eR1 w)) (I w (eQlB w)),
  mcopy (WS w) (Kl w (TT sf 2)) (Kl w (FINV sf)) (I w (eR1 w)) (I w (eR1 w)) (Kl w 0) (Kl w 0) (I w (eQlB w)) (Kl w 0),
  rectMul M nₘ (WR w) (SR sf) (Kl w (TT sf 3)) (Kl w (TT sf 1)) (Kl w (TT sf 2)) (I w (eM w)) (I w (eR1 w)) (I w (eR1 w)),
  mcopy (WS w) (Kl w (FX sf)) (Kl w (TT sf 3)) (I w (eM w)) (I w (eR1 w)) (I w (eLB w)) (Kl w 0) (Kl w 0) (Kl w 0),
  mcopy (WS w) (Kl w (TT sf 4)) (Kl w (FIN sf)) (I w (eM w)) (I w (eCL w)) (Kl w 0) (Kl w 0) (I w (eLB w)) (Kl w 0),
  mselR (WS w) (Kl w (TT sf 5)) (Kl w (TT sf 4)) (Kl w (KROWS w)) (I w (eR1 w)) (I w (eCL w)) (I w (eQlB w)),
  mselC (WS w) (Kl w (TT sf 6)) (Kl w (TT sf 5)) (Kl w (KCOMP w)) (I w (eR1 w)) (I w (eCNT w)) (I w (eLB w)),
  rectMul M nₘ (WR w) (SR sf) (Kl w (TT sf 7)) (Kl w (TT sf 3)) (Kl w (TT sf 6)) (I w (eM w)) (I w (eR1 w)) (I w (eCNT w)),
  mselC (WS w) (Kl w (TT sf 8)) (Kl w (TT sf 0)) (Kl w (KCOMP w)) (I w (eM w)) (I w (eCNT w)) (I w (eLB w)),
  mzip .sub (WS w) (Kl w (TT sf 9)) (Kl w (TT sf 8)) (Kl w (TT sf 7)) (I w (eM w)) (I w (eCNT w)),
  mcopy (WS w) (Kl w (FIN sf)) (Kl w (TT sf 9)) (I w (eM w)) (I w (eCNT w)) (I w (eL0B w)) (Kl w 0) (Kl w 0) (Kl w 0)]

def ph1fin (w : ℕ) : AlgebraicProgram F := seqs [
  sI w (KC w) (eL w) (eCNT w),
  sI w (KPH w) (eLV w) (.lit 2),
  sI w (KSIDE w) (eL w) (.lit 1),
  sI w (KPH w) (eL w) (.lit 0),
  sI w (KLV w) (.lit 0) (eL w)]

noncomputable def ph1 (M : AlgebraicProgram F) (nₘ w sf : ℕ) : AlgebraicProgram F :=
  seqs [ph1idx w, ph1fld M nₘ w sf, ph1fin w]

def ph2cc (w : ℕ) : AlgebraicProgram F :=
  forLoop (KJ w) (I w (eR2 w)) (sI w (KCC w) .cv (.rd (KCOMP w) (.add (eLB w) (.rd (KCOLS w) (.add (eQrB w) .cv)))))

noncomputable def ph2fld (M : AlgebraicProgram F) (nₘ w sf : ℕ) : AlgebraicProgram F := seqs [
  mcopy (WS w) (Kl w (TT sf 4)) (Kl w (FIN sf)) (I w (eM w)) (I w (eCL w)) (Kl w 0) (Kl w 0) (I w (eLB w)) (Kl w 0),
  mselR (WS w) (Kl w (TT sf 5)) (Kl w (TT sf 4)) (Kl w (KROWS w)) (I w (eR1 w)) (I w (eCL w)) (I w (eQlB w)),
  mselC (WS w) (Kl w (TT sf 6)) (Kl w (TT sf 5)) (Kl w (KCC w)) (I w (eR1 w)) (I w (eR2 w)) (Kl w 0),
  mcopy (WS w) (Kl w (TT sf 2)) (Kl w (FINV sf)) (I w (eR1 w)) (I w (eR1 w)) (Kl w 0) (Kl w 0) (I w (eQlB w)) (Kl w 0),
  rectMul M nₘ (WR w) (SR sf) (Kl w (TT sf 10)) (Kl w (TT sf 2)) (Kl w (TT sf 6)) (I w (eR1 w)) (I w (eR1 w)) (I w (eR2 w)),
  mcopy (WS w) (Kl w (TT sf 11)) (Kl w (FINV sf)) (I w (eR2 w)) (I w (eR2 w)) (Kl w 0) (Kl w 0) (I w (eQrB w)) (Kl w 0),
  rectMul M nₘ (WR w) (SR sf) (Kl w (TT sf 12)) (Kl w (TT sf 10)) (Kl w (TT sf 11)) (I w (eR1 w)) (I w (eR2 w)) (I w (eR2 w)),
  mcopy (WS w) (Kl w (TT sf 3)) (Kl w (FX sf)) (I w (eM w)) (I w (eR1 w)) (Kl w 0) (Kl w 0) (I w (eLB w)) (Kl w 0),
  mselR (WS w) (Kl w (TT sf 13)) (Kl w (TT sf 3)) (Kl w (KROWS w)) (I w (eR2 w)) (I w (eR1 w)) (I w (eQrB w)),
  rectMul M nₘ (WR w) (SR sf) (Kl w (TT sf 14)) (Kl w (TT sf 12)) (Kl w (TT sf 13)) (I w (eR1 w)) (I w (eR2 w)) (I w (eR1 w)),
  rectMul M nₘ (WR w) (SR sf) (Kl w (TT sf 15)) (Kl w (TT sf 11)) (Kl w (TT sf 13)) (I w (eR2 w)) (I w (eR2 w)) (I w (eR1 w)),
  mzip .add (WS w) (Kl w (TT sf 16)) (Kl w (TT sf 2)) (Kl w (TT sf 14)) (I w (eR1 w)) (I w (eR1 w)),
  mfill (WS w) (Kl w (TT sf 17)) (I w (eR1 w)) (I w (eR2 w)) 0,
  mzip .sub (WS w) (Kl w (TT sf 18)) (Kl w (TT sf 17)) (Kl w (TT sf 12)) (I w (eR1 w)) (I w (eR2 w)),
  mfill (WS w) (Kl w (TT sf 19)) (I w (eR2 w)) (I w (eR1 w)) 0,
  mzip .sub (WS w) (Kl w (TT sf 20)) (Kl w (TT sf 19)) (Kl w (TT sf 15)) (I w (eR2 w)) (I w (eR1 w)),
  mcopy (WS w) (Kl w (FINV sf)) (Kl w (TT sf 16)) (I w (eR1 w)) (I w (eR1 w)) (I w (eQB w)) (Kl w 0) (Kl w 0) (Kl w 0),
  mcopy (WS w) (Kl w (FINV sf)) (Kl w (TT sf 18)) (I w (eR1 w)) (I w (eR2 w)) (I w (eQB w)) (I w (eR1 w)) (Kl w 0) (Kl w 0),
  mcopy (WS w) (Kl w (FINV sf)) (Kl w (TT sf 20)) (I w (eR2 w)) (I w (eR1 w)) (I w (.add (eQB w) (eR1 w))) (Kl w 0) (Kl w 0) (Kl w 0),
  mcopy (WS w) (Kl w (FINV sf)) (Kl w (TT sf 11)) (I w (eR2 w)) (I w (eR2 w)) (I w (.add (eQB w) (eR1 w))) (I w (eR1 w)) (Kl w 0) (Kl w 0),
  .mul (IE.fa (Kl w (FDET sf)) (I w (eQ w)) (Kl w 0)) (IE.fa (Kl w (FDET sf)) (I w (eQl w)) (Kl w 0))
    (IE.fa (Kl w (FDET sf)) (I w (eQr w)) (Kl w 0))]

def ph2idx (w : ℕ) : AlgebraicProgram F := seqs [
  forLoop (KJ w) (I w (eR1 w)) (sI w (KSC w) .cv (.rd (KROWS w) (.add (eQlB w) .cv))),
  forLoop (KJ w) (I w (eR1 w)) (sI w (KROWS w) (.add (eQB w) .cv) (.rd (KSC w) .cv)),
  forLoop (KJ w) (I w (eR2 w)) (sI w (KSC w) .cv (.add (eM w) (.rd (KROWS w) (.add (eQrB w) .cv)))),
  forLoop (KJ w) (I w (eR2 w)) (sI w (KROWS w) (.add (.add (eQB w) (eR1 w)) .cv) (.rd (KSC w) .cv)),
  forLoop (KJ w) (I w (eR1 w)) (sI w (KSC w) .cv (.rd (KCOLS w) (.add (eQlB w) .cv))),
  forLoop (KJ w) (I w (eR1 w)) (sI w (KCOLS w) (.add (eQB w) .cv) (.rd (KSC w) .cv)),
  forLoop (KJ w) (I w (eR2 w)) (sI w (KCOLS w) (.add (.add (eQB w) (eR1 w)) .cv) (.rd (KCC w) .cv)),
  sI w (KR w) (eQ w) (.add (eR1 w) (eR2 w)),
  sI w (KLV w) (.lit 0) (.add (eLV w) (.lit 1))]

noncomputable def ph2 (M : AlgebraicProgram F) (nₘ w sf : ℕ) : AlgebraicProgram F :=
  seqs [ph2cc w, ph2fld M nₘ w sf, ph2idx w]

noncomputable def body (M : AlgebraicProgram F) (nₘ w sf : ℕ) : AlgebraicProgram F :=
  .branch (I w (.eq (.rd (KPH w) (eLV w)) (.lit 0)))
    (.branch (I w (.eq (eLV w) (.lit 0))) (leaf w sf) (ph0 w sf))
    (.branch (I w (.eq (.rd (KPH w) (eLV w)) (.lit 1))) (ph1 M nₘ w sf) (ph2 M nₘ w sf))

def mainCond (w : ℕ) : IndexExpr := I w (.lt (eLV w) (.add (.rd (KH w) (.lit 0)) (.lit 1)))

noncomputable def mainLoop (M : AlgebraicProgram F) (nₘ w sf : ℕ) : AlgebraicProgram F :=
  .loop (mainCond w) (body M nₘ w sf)

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

def AE.okc (P : ℕ → Prop) : AE → Prop
  | .lit _ => True
  | .cv => False
  | .rd κ i => P κ ∧ i.okc P
  | .add a b => a.okc P ∧ b.okc P
  | .sub a b => a.okc P ∧ b.okc P
  | .mul a b => a.okc P ∧ b.okc P
  | .eq a b => a.okc P ∧ b.okc P
  | .lt a b => a.okc P ∧ b.okc P

theorem AE.okc_ok {P : ℕ → Prop} : ∀ e : AE, e.okc P → e.ok P
  | .lit _, _ => trivial
  | .cv, h => h.elim
  | .rd _ i, ⟨h1, h2⟩ => ⟨h1, AE.okc_ok i h2⟩
  | .add a b, ⟨h1, h2⟩ => ⟨AE.okc_ok a h1, AE.okc_ok b h2⟩
  | .sub a b, ⟨h1, h2⟩ => ⟨AE.okc_ok a h1, AE.okc_ok b h2⟩
  | .mul a b, ⟨h1, h2⟩ => ⟨AE.okc_ok a h1, AE.okc_ok b h2⟩
  | .eq a b, ⟨h1, h2⟩ => ⟨AE.okc_ok a h1, AE.okc_ok b h2⟩
  | .lt a b, ⟨h1, h2⟩ => ⟨AE.okc_ok a h1, AE.okc_ok b h2⟩

theorem AE.ev_congrc {P : ℕ → Prop} {r r' : ℕ → ℕ} (h : ∀ κ, P κ → ∀ i, r (iaddr κ i) = r' (iaddr κ i))
    (j j' : ℕ) : ∀ e : AE, e.okc P → e.ev r j = e.ev r' j'
  | .lit _, _ => rfl
  | .cv, h' => h'.elim
  | .rd κ i, ⟨hκ, hi⟩ => by simp only [AE.ev]; rw [AE.ev_congrc h j j' i hi]; exact h κ hκ _
  | .add a b, ⟨ha, hb⟩ => by simp only [AE.ev]; rw [AE.ev_congrc h j j' a ha, AE.ev_congrc h j j' b hb]
  | .sub a b, ⟨ha, hb⟩ => by simp only [AE.ev]; rw [AE.ev_congrc h j j' a ha, AE.ev_congrc h j j' b hb]
  | .mul a b, ⟨ha, hb⟩ => by simp only [AE.ev]; rw [AE.ev_congrc h j j' a ha, AE.ev_congrc h j j' b hb]
  | .eq a b, ⟨ha, hb⟩ => by simp only [AE.ev]; rw [AE.ev_congrc h j j' a ha, AE.ev_congrc h j j' b hb]
  | .lt a b, ⟨ha, hb⟩ => by simp only [AE.ev]; rw [AE.ev_congrc h j j' a ha, AE.ev_congrc h j j' b hb]

def PK (w : ℕ) : ℕ → Prop := fun κ => w ≤ κ ∧ κ < w + 20

section
variable {F : Type*}

def IAg (w : ℕ) (s u : MachineState F) : Prop := ∀ κ, w ≤ κ → κ < w + 20 → ∀ i, arr u κ i = arr s κ i

theorem IAg.refl (w : ℕ) (s : MachineState F) : IAg w s s := fun _ _ _ _ => rfl
theorem IAg.trans {w : ℕ} {s t u : MachineState F} (h1 : IAg w s t) (h2 : IAg w t u) : IAg w s u :=
  fun κ a b i => (h2 κ a b i).trans (h1 κ a b i)
theorem IAg.of_eff [Zero F] {w : ℕ} {KF KI : ℕ → Prop} {s t : MachineState F} (h : Eff KF KI s t)
    (hK : ∀ κ, w ≤ κ → κ < w + 20 → ¬ KI κ) : IAg w s t :=
  fun κ a b i => h.frI κ (hK κ a b) i
end

@[simp] theorem eval_Kl (w k n : ℕ) (r : ℕ → ℕ) : (Kl w k).eval n r = k := rfl

theorem ev_I {F : Type*} {w n : ℕ} {s u : MachineState F} (h : IAg w s u) {e : AE} (he : e.okc (PK w)) :
    (I w e).eval n u.indices = e.ev s.indices 0 := by
  rw [I, AE.eval_ie_s]
  exact AE.ev_congrc (fun κ hκ i => h κ hκ.1 hκ.2 i) _ _ e he

theorem ev_s {F : Type*} {w : ℕ} {s u : MachineState F} (h : IAg w s u) {e : AE} (he : e.okc (PK w))
    (j : ℕ) : e.ev u.indices j = e.ev s.indices 0 :=
  AE.ev_congrc (fun κ hκ i => h κ hκ.1 hκ.2 i) _ _ e he

theorem pk_kw (w : ℕ) : ∀ κ, PK w κ → ¬ Kw (WS w) κ := by
  intro κ h h'; simp only [PK, Kw, WS] at h h'; omega
theorem pk_wr (w : ℕ) : ∀ κ, PK w κ → ¬ (WR w ≤ κ) := by
  intro κ h h'; simp only [PK, WR] at h h'; omega
theorem kj_kw (w : ℕ) : ¬ Kw (WS w) (KJ w) := by simp [Kw]
theorem kj_wr (w : ℕ) : ¬ (WR w ≤ KJ w) := by simp

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

omit [DecidableEq F] in
theorem iag_kw {w : ℕ} (_hw : 10 ≤ w) {KF : ℕ → Prop} {s t : MachineState F} (h : Eff KF (Kw (WS w)) s t) :
    IAg w s t := IAg.of_eff h (fun κ a b h' => by simp only [Kw, WS] at h'; omega)

theorem mcopy_step (w : ℕ) (hw : 10 ≤ w) (κZ κX : ℕ) (a b zi zj xi xj : AE) (s u : MachineState F)
    (hag : IAg w s u) (ha : a.okc (PK w)) (hb : b.okc (PK w)) (hzi : zi.okc (PK w))
    (hzj : zj.okc (PK w)) (hxi : xi.okc (PK w)) (hxj : xj.okc (PK w)) (hne : κZ ≠ κX) :
    ∃ t, Runs n inp (mcopy (WS w) (Kl w κZ) (Kl w κX) (I w a) (I w b) (I w zi) (I w zj) (I w xi) (I w xj)) u t ∧
      (∀ p q, mat t κZ p q =
        if zi.ev s.indices 0 ≤ p ∧ p < zi.ev s.indices 0 + a.ev s.indices 0 ∧
           zj.ev s.indices 0 ≤ q ∧ q < zj.ev s.indices 0 + b.ev s.indices 0
        then mat u κX (p - zi.ev s.indices 0 + xi.ev s.indices 0) (q - zj.ev s.indices 0 + xj.ev s.indices 0)
        else mat u κZ p q) ∧
      Eff (· = κZ) (Kw (WS w)) u t ∧ IAg w s t ∧ t.cost = u.cost := by
  obtain ⟨t, ht, hv, he, hc⟩ := mcopy_spec (n := n) (inp := inp) (WS w) (Kl w κZ) (Kl w κX) (I w a) (I w b)
    (I w zi) (I w zj) (I w xi) (I w xj) u (by simp)
    (AE.stabL (pk_kw w) (kj_kw w) [.lit κZ, .lit κX, a, b, zi, zj, xi, xj] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨trivial, trivial, AE.okc_ok _ ha, AE.okc_ok _ hb, AE.okc_ok _ hzi, AE.okc_ok _ hzj,
        AE.okc_ok _ hxi, AE.okc_ok _ hxj⟩))
    (by simpa using hne)
  simp only [eval_Kl, ev_I hag ha, ev_I hag hb, ev_I hag hzi, ev_I hag hzj, ev_I hag hxi, ev_I hag hxj] at hv he
  exact ⟨t, ht, hv, he, hag.trans (iag_kw hw he), hc⟩

theorem mselR_step (w : ℕ) (hw : 10 ≤ w) (κZ κX κρ : ℕ) (a b o : AE) (s u : MachineState F)
    (hag : IAg w s u) (ha : a.okc (PK w)) (hb : b.okc (PK w)) (ho : o.okc (PK w))
    (hne : κZ ≠ κX) (hρ : ¬ Kw (WS w) κρ) :
    ∃ t, Runs n inp (mselR (WS w) (Kl w κZ) (Kl w κX) (Kl w κρ) (I w a) (I w b) (I w o)) u t ∧
      (∀ p q, mat t κZ p q =
        if p < a.ev s.indices 0 ∧ q < b.ev s.indices 0
        then mat u κX (arr u κρ (p + o.ev s.indices 0)) q else mat u κZ p q) ∧
      Eff (· = κZ) (Kw (WS w)) u t ∧ IAg w s t ∧ t.cost = u.cost := by
  obtain ⟨t, ht, hv, he, hc⟩ := mselR_spec (n := n) (inp := inp) (WS w) (Kl w κZ) (Kl w κX) (Kl w κρ)
    (I w a) (I w b) (I w o) u (by simp)
    (AE.stabL (pk_kw w) (kj_kw w) [.lit κZ, .lit κX, .lit κρ, a, b, o] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨trivial, trivial, trivial, AE.okc_ok _ ha, AE.okc_ok _ hb, AE.okc_ok _ ho⟩))
    (by simpa using hne) (by simpa using hρ)
  simp only [eval_Kl, ev_I hag ha, ev_I hag hb, ev_I hag ho] at hv he
  exact ⟨t, ht, hv, he, hag.trans (iag_kw hw he), hc⟩

theorem mselC_step (w : ℕ) (hw : 10 ≤ w) (κZ κX κγ : ℕ) (a b o : AE) (s u : MachineState F)
    (hag : IAg w s u) (ha : a.okc (PK w)) (hb : b.okc (PK w)) (ho : o.okc (PK w))
    (hne : κZ ≠ κX) (hγ : ¬ Kw (WS w) κγ) :
    ∃ t, Runs n inp (mselC (WS w) (Kl w κZ) (Kl w κX) (Kl w κγ) (I w a) (I w b) (I w o)) u t ∧
      (∀ p q, mat t κZ p q =
        if p < a.ev s.indices 0 ∧ q < b.ev s.indices 0
        then mat u κX p (arr u κγ (q + o.ev s.indices 0)) else mat u κZ p q) ∧
      Eff (· = κZ) (Kw (WS w)) u t ∧ IAg w s t ∧ t.cost = u.cost := by
  obtain ⟨t, ht, hv, he, hc⟩ := mselC_spec (n := n) (inp := inp) (WS w) (Kl w κZ) (Kl w κX) (Kl w κγ)
    (I w a) (I w b) (I w o) u (by simp)
    (AE.stabL (pk_kw w) (kj_kw w) [.lit κZ, .lit κX, .lit κγ, a, b, o] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨trivial, trivial, trivial, AE.okc_ok _ ha, AE.okc_ok _ hb, AE.okc_ok _ ho⟩))
    (by simpa using hne) (by simpa using hγ)
  simp only [eval_Kl, ev_I hag ha, ev_I hag hb, ev_I hag ho] at hv he
  exact ⟨t, ht, hv, he, hag.trans (iag_kw hw he), hc⟩

theorem mzip_step (op : ZOp) (w : ℕ) (hw : 10 ≤ w) (κZ κX κY : ℕ) (a b : AE) (s u : MachineState F)
    (hag : IAg w s u) (ha : a.okc (PK w)) (hb : b.okc (PK w)) (hne : κZ ≠ κX ∧ κZ ≠ κY) :
    ∃ t, Runs n inp (mzip op (WS w) (Kl w κZ) (Kl w κX) (Kl w κY) (I w a) (I w b)) u t ∧
      (∀ p q, mat t κZ p q =
        if p < a.ev s.indices 0 ∧ q < b.ev s.indices 0
        then op.eval (mat u κX p q) (mat u κY p q) else mat u κZ p q) ∧
      Eff (· = κZ) (Kw (WS w)) u t ∧ IAg w s t ∧ t.cost = u.cost + a.ev s.indices 0 * b.ev s.indices 0 := by
  obtain ⟨t, ht, hv, he, hc⟩ := mzip_spec (n := n) (inp := inp) op (WS w) (Kl w κZ) (Kl w κX) (Kl w κY)
    (I w a) (I w b) u (by simp)
    (AE.stabL (pk_kw w) (kj_kw w) [.lit κZ, .lit κX, .lit κY, a, b] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨trivial, trivial, trivial, AE.okc_ok _ ha, AE.okc_ok _ hb⟩))
    (by simpa using hne)
  simp only [eval_Kl, ev_I hag ha, ev_I hag hb] at hv he hc
  exact ⟨t, ht, hv, he, hag.trans (iag_kw hw he), hc⟩

theorem mfill_step (w : ℕ) (hw : 10 ≤ w) (κZ : ℕ) (a b : AE) (v : F) (s u : MachineState F)
    (hag : IAg w s u) (ha : a.okc (PK w)) (hb : b.okc (PK w)) :
    ∃ t, Runs n inp (mfill (WS w) (Kl w κZ) (I w a) (I w b) v) u t ∧
      (∀ p q, mat t κZ p q = if p < a.ev s.indices 0 ∧ q < b.ev s.indices 0 then v else mat u κZ p q) ∧
      Eff (· = κZ) (Kw (WS w)) u t ∧ IAg w s t ∧ t.cost = u.cost := by
  obtain ⟨t, ht, hv, he, hc⟩ := mfill_spec (n := n) (inp := inp) (WS w) (Kl w κZ) (I w a) (I w b) v
    u (by simp)
    (AE.stabL (pk_kw w) (kj_kw w) [.lit κZ, a, b] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨trivial, AE.okc_ok _ ha, AE.okc_ok _ hb⟩))
  simp only [eval_Kl, ev_I hag ha, ev_I hag hb] at hv he
  exact ⟨t, ht, hv, he, hag.trans (iag_kw hw he), hc⟩

theorem rect_step (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf : ℕ) (hw : 10 ≤ w) (κZ κX κY : ℕ) (a b c : AE) (s u : MachineState F)
    (hag : IAg w s u) (ha : a.okc (PK w)) (hb : b.okc (PK w)) (hc : c.okc (PK w))
    (hZX : κZ ≠ κX) (hZY : κZ ≠ κY)
    (hk : ∀ k ∈ [κZ, κX, κY], 10 ≤ k ∧ k < SR sf) (hfr : Fresh u) :
    ∃ t, Runs n inp (rectMul M nₘ (WR w) (SR sf) (Kl w κZ) (Kl w κX) (Kl w κY) (I w a) (I w b) (I w c)) u t ∧
      (∀ p q, mat t κZ p q =
        if p < a.ev s.indices 0 ∧ q < c.ev s.indices 0
        then ∑ k ∈ range (b.ev s.indices 0), mat u κX p k * mat u κY k q
        else mat u κZ p q) ∧
      Eff (fun κ => κ = κZ ∨ SR sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF)
        (fun κ => WR w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) u t ∧ IAg w s t ∧
      (t.cost : ℝ) ≤ u.cost + rmK Cₘ nₘ * fb ω (a.ev s.indices 0) (b.ev s.indices 0) (c.ev s.indices 0) := by
  have hk' : ∀ k ∈ [κZ, κX, κY], 10 ≤ k ∧ k < SR sf := hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk'
  obtain ⟨t, ht, hv, he, hcost⟩ := rectMul_spec (n := n) (inp := inp) M hM hω hω3 (WR w) (SR sf)
    (Kl w κZ) (Kl w κX) (Kl w κY) (I w a) (I w b) (I w c) u (by simp) (by simp)
    (AE.stabL (pk_wr w) (kj_wr w) [.lit κZ, .lit κX, .lit κY, a, b, c] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨trivial, trivial, trivial, AE.okc_ok _ ha, AE.okc_ok _ hb, AE.okc_ok _ hc⟩))
    (by simpa using hZX) (by simpa using hZY)
    (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, eval_Kl,
        KBUF, KOBUF]
      omega) hfr
  simp only [eval_Kl, ev_I hag ha, ev_I hag hb, ev_I hag hc] at hv he hcost
  refine ⟨t, ht, hv, he, hag.trans (IAg.of_eff he (fun κ a b h' => by
    simp only [WR, KCTR, KDIM, KOCT] at h'; omega)), ?_⟩
  unfold fb; rw [← mul_assoc]; exact hcost

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

def AF (sf B ℓ σ : ℕ) (κ x _y : ℕ) : Prop :=
  sf + 10 ≤ κ ∨ κ = KBUF ∨ κ = KOBUF ∨ (κ = FIN sf ∧ x / B < ℓ) ∨ (κ = FX sf ∧ x / B ≤ ℓ) ∨
  (κ = FINV sf ∧ (x / B < 2 * ℓ ∨ x / B = 2 * ℓ + σ)) ∨ (κ = FDET sf ∧ (x < 2 * ℓ ∨ x = 2 * ℓ + σ))

def AI (w B ℓ σ : ℕ) (κ x : ℕ) : Prop :=
  w + 12 ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT ∨ κ = KLV w ∨ (κ = KPH w ∧ x ≤ ℓ) ∨
  (κ = KSIDE w ∧ x < ℓ) ∨ (κ = KC w ∧ x < ℓ) ∨ (κ = KR w ∧ (x < 2 * ℓ ∨ x = 2 * ℓ + σ)) ∨
  ((κ = KROWS w ∨ κ = KCOLS w) ∧ (x / B < 2 * ℓ ∨ x / B = 2 * ℓ + σ)) ∨ (κ = KCOMP w ∧ x / B ≤ ℓ)

theorem AF_mono {sf B ℓ σ σ' : ℕ} (hσ : σ' ≤ 1) :
    ∀ κ x y, AF sf B ℓ σ' κ x y → AF sf B (ℓ + 1) σ κ x y := by
  intro κ x y h; unfold AF at h ⊢
  generalize x / B = d at h ⊢
  rcases h with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl (by omega)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, Or.inl (by omega)⟩)))))

theorem AI_mono {w B ℓ σ σ' : ℕ} (hσ : σ' ≤ 1) :
    ∀ κ x, AI w B ℓ σ' κ x → AI w B (ℓ + 1) σ κ x := by
  intro κ x h; unfold AI at h ⊢
  generalize x / B = d at h ⊢
  rcases h with h | h | h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl (by omega)⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, Or.inl (by omega)⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩)))))))))

theorem div_ofs {B : ℕ} (hB : 0 < B) (ℓ i : ℕ) (hi : i < B) : (ℓ * B + i) / B = ℓ := by
  rw [add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hi, zero_add]

section
variable {F : Type*}

def InM (sf B : ℕ) (s : MachineState F) (ℓ : ℕ) : ℕ → ℕ → F := fun i j => mat s (FIN sf) (ℓ * B + i) j

def Res (w sf B : ℕ) (s : MachineState F) (q : ℕ) : RMRes F :=
  ⟨arr s (KR w) q, fun a => arr s (KROWS w) (q * B + a), fun a => arr s (KCOLS w) (q * B + a),
   fun a b => mat s (FINV sf) (q * B + a) b, mat s (FDET sf) q 0⟩

structure Ctx (w H B : ℕ) (s : MachineState F) : Prop where
  hH : arr s (KH w) 0 = H
  hB : arr s (KBIG w) 0 = B
  hpow : ∀ i ≤ H, arr s (KPOW w) i = 2 ^ i

structure Pre [Zero F] (w H C0 B ℓ : ℕ) (s : MachineState F) : Prop where
  ctx : Ctx w H B s
  lv : arr s (KLV w) 0 = ℓ
  ph : arr s (KPH w) ℓ = 0
  le : ℓ ≤ H
  cle : arr s (KC w) ℓ ≤ C0
  side : arr s (KSIDE w) ℓ ≤ 1
  fresh : Fresh s

theorem Ctx.of_win [Zero F] {w sf H B ℓ σ : ℕ} (hw10 : 10 ≤ w) {s t : MachineState F} (h : Ctx w H B s)
    (hw : WIn (AF sf B ℓ σ) (AI w B ℓ σ) s t) : Ctx w H B t := by
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [hw.i _ _ (by unfold AI; simp only [KCTR, KDIM, KOCT, KLV, KPH, KSIDE, KC, KR, KROWS, KCOLS, KCOMP]; simp; omega), h.hH]
  · rw [hw.i _ _ (by unfold AI; simp only [KCTR, KDIM, KOCT, KLV, KPH, KSIDE, KC, KR, KROWS, KCOLS, KCOMP]; simp; omega), h.hB]
  · rw [hw.i _ _ (by unfold AI; simp only [KCTR, KDIM, KOCT, KLV, KPH, KSIDE, KC, KR, KROWS, KCOLS, KCOMP]; simp), h.hpow i hi]

variable [Zero F]

theorem win_setArr {AF : ℕ → ℕ → ℕ → Prop} {AI : ℕ → ℕ → Prop} (s : MachineState F) (κ i v : ℕ)
    (hA : AI κ i) (hκ : κ ≠ KCTR) : WIn AF AI s (setArr s κ i v) :=
  ⟨fun _ _ _ _ => rfl, fun κ' i' h => by
    simp only [arr_setArr]; rw [if_neg]; rintro ⟨rfl, rfl⟩; exact h hA,
   rfl, (Eff.setArr s κ i v hκ).fresh, (Eff.setArr s κ i v hκ).ctr⟩

theorem win_setMat {AF : ℕ → ℕ → ℕ → Prop} {AI : ℕ → ℕ → Prop} (s : MachineState F) (κ i j : ℕ) (v : F)
    (hA : AF κ i j) : WIn AF AI s (setMat s κ i j v) :=
  ⟨fun κ' i' j' h => by
    simp only [mat_setMat]; rw [if_neg]; rintro ⟨rfl, rfl, rfl⟩; exact h hA,
   fun _ _ _ => rfl, rfl, (Eff.setMat s κ i j v).fresh, (Eff.setMat s κ i j v).ctr⟩

theorem win_charge {AF : ℕ → ℕ → ℕ → Prop} {AI : ℕ → ℕ → Prop} (s : MachineState F) (a b : ℕ) :
    WIn AF AI s (charge s a b) := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, id, le_rfl⟩

theorem win_temp {sf B ℓ σ w : ℕ} {κZ : ℕ} (hZ : sf + 10 ≤ κZ) {s t : MachineState F}
    (h : Eff (· = κZ) (Kw (WS w)) s t) : WIn (AF sf B ℓ σ) (AI w B ℓ σ) s t :=
  WIn.of_eff' h (fun κ hκ x y => by subst hκ; unfold AF; left; exact hZ)
    (fun κ hκ x => by simp only [Kw, WS] at hκ; unfold AI; left; omega)

theorem win_rect {sf B ℓ σ w : ℕ} {κZ : ℕ} (hZ : sf + 10 ≤ κZ) {s t : MachineState F}
    (h : Eff (fun κ => κ = κZ ∨ SR sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF)
        (fun κ => WR w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) s t) :
    WIn (AF sf B ℓ σ) (AI w B ℓ σ) s t :=
  WIn.of_eff' h (fun κ hκ x y => by
      simp only [SR] at hκ; unfold AF
      rcases hκ with h | h | h | h
      · left; omega
      · left; omega
      · right; left; exact h
      · right; right; left; exact h)
    (fun κ hκ x => by
      simp only [WR] at hκ; unfold AI
      rcases hκ with h | h | h | h
      · left; omega
      · right; left; exact h
      · right; right; left; exact h
      · right; right; right; left; exact h)

theorem win_region {sf B ℓ σ w : ℕ} {κZ : ℕ} {s t : MachineState F}
    (h : Eff (· = κZ) (Kw (WS w)) s t) (R : ℕ → ℕ → Prop)
    (hR : ∀ p q, ¬ R p q → mat t κZ p q = mat s κZ p q) (hA : ∀ p q, R p q → AF sf B ℓ σ κZ p q) :
    WIn (AF sf B ℓ σ) (AI w B ℓ σ) s t := WIn.of_eff h (fun κ p q hκ hn => by subst hκ; exact hR p q (fun hr => hn (hA p q hr)))
    (fun κ hκ x => by simp only [Kw, WS] at hκ; unfold AI; left; omega)

end

theorem win_idx {F : Type*} [Zero F] {sf B ℓ σ w : ℕ} {KI : ℕ → Prop} {s t : MachineState F}
    (h : Eff (fun _ => False) KI s t) (hI : ∀ κ, KI κ → ∀ x, AI w B ℓ σ κ x) :
    WIn (AF sf B ℓ σ) (AI w B ℓ σ) s t :=
  WIn.of_eff' h (fun _ h => h.elim) hI

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

omit [Field F] [DecidableEq F] in
theorem seqs_cons2 (p q : AlgebraicProgram F) (ps : List (AlgebraicProgram F)) :
    seqs (p :: q :: ps) = .sequence p (seqs (q :: ps)) := rfl

theorem runs_sI {Q : ℕ → Prop} (w κ : ℕ) (d v : AE) (s u : MachineState F)
    (hag : ∀ κ', Q κ' → ∀ i, arr u κ' i = arr s κ' i) (hd : d.okc Q) (hv : v.okc Q) :
    Runs n inp (sI w κ d v) u (setArr u κ (d.ev s.indices 0) (v.ev s.indices 0)) := by
  have := runs_setI' (n := n) (inp := inp) (KJ w) κ d v u
  rwa [AE.ev_congrc hag _ 0 d hd, AE.ev_congrc hag _ 0 v hv] at this

theorem two_pow_lt {H C0 B L : ℕ} (hB : B = 2 ^ H + C0 + 1) (hL : L ≤ H) : 2 ^ L < B := by
  have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hL; omega

theorem ph0_spec (w sf H C0 B : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hBdef : B = 2 ^ H + C0 + 1)
    (L : ℕ) (s : MachineState F) (hp : Pre w H C0 B (L + 1) s) :
    ∃ t, Runs n inp (ph0 w sf) s t ∧ Pre w H C0 B L t ∧ arr t (KSIDE w) L = 0 ∧
      arr t (KC w) L = arr s (KC w) (L + 1) ∧
      (∀ i < 2 ^ L, ∀ j < arr s (KC w) (L + 1), InM sf B t L i j = InM sf B s (L + 1) i j) ∧
      arr t (KPH w) (L + 1) = 1 ∧
      WIn (AF sf B (L + 1) (arr s (KSIDE w) (L + 1))) (AI w B (L + 1) (arr s (KSIDE w) (L + 1))) s t ∧
      t.cost = s.cost := by
  obtain ⟨hctx, hlv, hph, hle, hcle, hside, hfr⟩ := hp
  obtain ⟨hH, hB, hpow⟩ := hctx
  simp only [KLV, KH, KBIG, KPOW, KC, KSIDE, KPH] at hH hB hpow hlv hph hcle hside ⊢
  set σ := arr s (w + 4) (L + 1)
  set C := arr s (w + 5) (L + 1)
  have hBpos : 0 < B := by rw [hBdef]; exact Nat.succ_pos _
  have hmB : 2 ^ L < B := two_pow_lt (L := L) hBdef (by omega)
  have eM_v : (eM w).ev s.indices 0 = 2 ^ L := by
    simp [eM, eL, eLV, hlv]; exact hpow L (by omega)
  have eCL_v : (eCL w).ev s.indices 0 = C := by simp [eCL, eLV, hlv, C]
  have eLB_v : (eLB w).ev s.indices 0 = (L + 1) * B := by simp [eLB, eLV, eB, hlv, hB]
  have eL0B_v : (eL0B w).ev s.indices 0 = L * B := by simp [eL0B, eL, eLV, eB, hlv, hB]
  have eL_v : (eL w).ev s.indices 0 = L := by simp [eL, eLV, hlv]
  have eLV_v : (eLV w).ev s.indices 0 = L + 1 := by simp [eLV, hlv]

  obtain ⟨u1, r1, v1, e1, a1, c1⟩ := mcopy_step (n := n) (inp := inp) w hw (TT sf 0) (FIN sf) (eM w) (eCL w)
    (.lit 0) (.lit 0) (eLB w) (.lit 0) s s (IAg.refl w s)
    (by simp [AE.okc, eM, eL, eLV, PK]) (by simp [AE.okc, eCL, eLV, PK]) trivial trivial
    (by simp [AE.okc, eLB, eLV, eB, PK]) trivial (by simp)
  simp only [eM_v, eCL_v, eLB_v, AE.ev_lit] at v1

  obtain ⟨u2, r2, v2, e2, a2, c2⟩ := mcopy_step (n := n) (inp := inp) w hw (FIN sf) (TT sf 0) (eM w) (eCL w)
    (eL0B w) (.lit 0) (.lit 0) (.lit 0) s u1 a1
    (by simp [AE.okc, eM, eL, eLV, PK]) (by simp [AE.okc, eCL, eLV, PK])
    (by simp [AE.okc, eL0B, eL, eLV, eB, PK]) trivial trivial trivial (by simp)
  simp only [eM_v, eCL_v, eL0B_v, AE.ev_lit] at v2
  have hu2 : ∀ κ i, w ≤ κ → κ < w + 20 → arr u2 κ i = arr s κ i := fun κ i h1 h2 => a2 κ h1 h2 i

  set t1 := setArr u2 (KC w) L C
  set t2 := setArr t1 (KPH w) (L + 1) 1
  set t3 := setArr t2 (KSIDE w) L 0
  set t4 := setArr t3 (KPH w) L 0
  set t := setArr t4 (KLV w) 0 L
  have q1 : Runs n inp (sI w (KC w) (eL w) (eCL w)) u2 t1 := by
    have := runs_sI (n := n) (inp := inp) (Q := fun κ => κ = w ∨ κ = w + 5) w (KC w) (eL w) (eCL w) s u2
      (by intro κ hκ i; rcases hκ with rfl | rfl <;> simp [hu2]) (by simp [AE.okc, eL, eLV])
      (by simp [AE.okc, eCL, eLV])
    rwa [eL_v, eCL_v] at this
  have q2 : Runs n inp (sI w (KPH w) (eLV w) (.lit 1)) t1 t2 := by
    have := runs_sI (n := n) (inp := inp) (Q := fun κ => κ = w) w (KPH w) (eLV w) (.lit 1) s t1
      (by intro κ hκ i; subst hκ; simp [t1, hu2]) (by simp [AE.okc, eLV]) trivial
    rwa [eLV_v] at this
  have q3 : Runs n inp (sI w (KSIDE w) (eL w) (.lit 0)) t2 t3 := by
    have := runs_sI (n := n) (inp := inp) (Q := fun κ => κ = w) w (KSIDE w) (eL w) (.lit 0) s t2
      (by intro κ hκ i; subst hκ; simp [t1, t2, hu2]) (by simp [AE.okc, eL, eLV]) trivial
    rwa [eL_v] at this
  have q4 : Runs n inp (sI w (KPH w) (eL w) (.lit 0)) t3 t4 := by
    have := runs_sI (n := n) (inp := inp) (Q := fun κ => κ = w) w (KPH w) (eL w) (.lit 0) s t3
      (by intro κ hκ i; subst hκ; simp [t1, t2, t3, hu2]) (by simp [AE.okc, eL, eLV]) trivial
    rwa [eL_v] at this
  have q5 : Runs n inp (sI w (KLV w) (.lit 0) (eL w)) t4 t := by
    have := runs_sI (n := n) (inp := inp) (Q := fun κ => κ = w) w (KLV w) (.lit 0) (eL w) s t4
      (by intro κ hκ i; subst hκ; simp [t1, t2, t3, t4, hu2]) trivial (by simp [AE.okc, eL, eLV])
    rwa [eL_v] at this
  have hrun : Runs n inp (ph0 w sf) s t :=
    Runs.seq r1 (Runs.seq r2 (Runs.seq q1 (Runs.seq q2 (Runs.seq q3 (Runs.seq q4 q5)))))

  have hmt : ∀ κ i j, mat t κ i j = mat u2 κ i j := fun _ _ _ => rfl
  have hwin : WIn (AF sf B (L + 1) σ) (AI w B (L + 1) σ) s t := by
    refine (win_temp (by simp) e1).trans ((win_region e2 (fun p q => L * B ≤ p ∧ p < L * B + 2 ^ L)
      (fun p q hpq => ?_) (fun p q hpq => ?_)).trans ?_)
    · rw [v2]; rw [if_neg (fun h => hpq ⟨h.1, h.2.1⟩)]
    · unfold AF; right; right; right; left
      refine ⟨rfl, ?_⟩
      have : p / B = L := by
        have := div_ofs hBpos L (p - L * B) (by omega)
        rwa [Nat.add_sub_cancel' hpq.1] at this
      omega
    refine (win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KC, KPH, KSIDE, KLV]; omega)).trans
      ((win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KC, KPH, KSIDE, KLV]; omega)).trans
      ((win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KC, KPH, KSIDE, KLV]; omega)).trans
      ((win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KC, KPH, KSIDE, KLV]; omega)).trans
      (win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KC, KPH, KSIDE, KLV]; omega)))))
  refine ⟨t, hrun, ⟨Ctx.of_win hw ⟨hH, hB, hpow⟩ hwin, ?_, ?_, by omega, ?_, ?_, hwin.fresh hfr⟩,
    ?_, ?_, ?_, ?_, hwin, ?_⟩
  · simp [t]
  · simp [t, t1, t2, t3, t4]
  · simp [t, t1, t2, t3, t4]; omega
  · simp [t, t1, t2, t3, t4]
  · simp [t, t1, t2, t3, t4]
  · simp [t, t1, t2, t3, t4]
  · intro i hi j hj
    simp only [InM, hmt]
    rw [v2, if_pos ⟨by omega, by omega, by omega, by omega⟩, v1]
    simp only [Nat.add_sub_cancel_left, Nat.add_zero, Nat.sub_zero]
    rw [if_pos ⟨by omega, by omega, by omega, by omega⟩, add_comm]
  · simp [t, t1, t2, t3, t4]
  · simp only [t, t1, t2, t3, t4, setArr_cost]; rw [c2, c1]
end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

omit [Field F] [DecidableEq F] in
theorem eval_I_s (w n : ℕ) (s : MachineState F) (e : AE) :
    (I w e).eval n s.indices = e.ev s.indices (arr s (KJ w) 0) := AE.eval_ie_s n s (KJ w) e

theorem leafScan_spec (w sf : ℕ) (hw : 10 ≤ w) (s : MachineState F) (C : ℕ)
    (hC : arr s (KC w) 0 = C) (hF : arr s (KFOUND w) 0 = 0) :
    ∃ t, Runs n inp (leafScan w sf) s t ∧
      Eff (fun _ => False) (fun κ => κ = KFLAG w ∨ κ = KFOUND w ∨ κ = KPOS w ∨ κ = KJ w) s t ∧
      t.cost = s.cost + C ∧
      ((arr t (KFOUND w) 0 = 0 ∧ ∀ j < C, mat s (FIN sf) 0 j = 0) ∨
       (arr t (KFOUND w) 0 = 1 ∧ arr t (KPOS w) 0 < C ∧ mat s (FIN sf) 0 (arr t (KPOS w) 0) ≠ 0)) := by
  have hlen : (I w (.rd (KC w) (.lit 0))).eval n s.indices = C := by
    rw [eval_I_s]; simpa using hC
  let KI : ℕ → Prop := fun κ => κ = KFLAG w ∨ κ = KFOUND w ∨ κ = KPOS w ∨ κ = KJ w
  have kFLAG : KI (KFLAG w) := Or.inl rfl
  have kFOUND : KI (KFOUND w) := Or.inr (Or.inl rfl)
  have kPOS : KI (KPOS w) := Or.inr (Or.inr (Or.inl rfl))
  have kJ : KI (KJ w) := Or.inr (Or.inr (Or.inr rfl))
  let Inv : ℕ → MachineState F → Prop := fun k u =>
    Eff (fun _ => False) KI s u ∧ u.cost = s.cost + k ∧
      ((arr u (KFOUND w) 0 = 0 ∧ ∀ j < k, mat s (FIN sf) 0 j = 0) ∨
       (arr u (KFOUND w) 0 = 1 ∧ arr u (KPOS w) 0 < k ∧ mat s (FIN sf) 0 (arr u (KPOS w) 0) ≠ 0))
  have hctr : ∀ κ, KI κ → κ ≠ KCTR := by
    intro κ h; simp only [KI, KFLAG, KFOUND, KPOS, KJ, KCTR] at h ⊢; omega
  have upd : ∀ {u : MachineState F} {κ : ℕ}, Eff (fun _ => False) KI s u → KI κ → ∀ x v,
      Eff (fun _ => False) KI s (setArr u κ x v) := fun h1 hκ x v =>
    (h1.trans (Eff.setArr _ _ x v (hctr _ hκ))).mono (fun _ h => h.elim id id)
      (fun κ' h => by rcases h with h | h; exact h; rw [h]; exact hκ)
  have hstab : ∀ k u x v, Inv k u → Inv k (setArr u (KJ w) x v) := by
    intro k u x v ⟨h1, h2, h3⟩
    refine ⟨upd h1 kJ x v, by simpa using h2, ?_⟩
    have a1 : arr (setArr u (KJ w) x v) (KFOUND w) 0 = arr u (KFOUND w) 0 := by simp
    have a2 : arr (setArr u (KJ w) x v) (KPOS w) 0 = arr u (KPOS w) 0 := by simp
    rw [a1, a2]; exact h3
  obtain ⟨t, ht, hI⟩ := for1_gen (n := n) (inp := inp) (KJ w) (I w (.rd (KC w) (.lit 0)))
    (.sequence (.zeroTest (IE.ia (Kl w (KFLAG w)) (Kl w 0)) (IE.fa (Kl w (FIN sf)) (Kl w 0) (I w .cv)))
      (.branch (I w (.eq (.rd (KFLAG w) (.lit 0)) (.lit 0)))
        (.sequence (sI w (KFOUND w) (.lit 0) (.lit 1)) (sI w (KPOS w) (.lit 0) .cv)) .skip)) s Inv hstab
    ⟨(Eff.refl s).mono (fun _ h => h) (fun _ h => h.elim), by simp, Or.inl ⟨hF, fun j hj => absurd hj (by omega)⟩⟩
    (by
      intro k hk u ⟨h1, h2, h3⟩ hu0 hu1
      rw [hlen] at hk hu1
      have hz := runs_zeroTest (n := n) (inp := inp) (Kl w (KFLAG w)) (Kl w 0) (Kl w (FIN sf)) (Kl w 0)
        (I w .cv) u
      simp only [eval_Kl, eval_I_s, AE.ev_cv, hu0] at hz
      have hmu : mat u (FIN sf) 0 k = mat s (FIN sf) 0 k := h1.frF _ id _ _
      rw [hmu] at hz
      obtain ⟨u', hu'⟩ : ∃ u', u' = charge (setArr u (KFLAG w) 0 (if mat s (FIN sf) 0 k = 0 then 1 else 0)) 0 1 :=
        ⟨_, rfl⟩
      rw [← hu'] at hz
      have e' : Eff (fun _ => False) KI s u' := by
        rw [hu']; exact ((upd h1 kFLAG 0 _).trans (Eff.charge _ 0 1)).mono (fun _ h => h.elim id id) (fun κ h => h.elim id False.elim)
      have hJ0 : arr u' (KJ w) 0 = k := by
        rw [hu']; simp only [arr_charge, arr_setArr]; rw [if_neg (by simp)]; exact hu0
      have hJ1 : arr u' (KJ w) 1 = C := by
        rw [hu']; simp only [arr_charge, arr_setArr]; rw [if_neg (by simp)]; exact hu1
      have hFu : arr u' (KFOUND w) 0 = arr u (KFOUND w) 0 := by
        rw [hu']; simp only [arr_charge, arr_setArr]; rw [if_neg (by simp)]
      have hPu : arr u' (KPOS w) 0 = arr u (KPOS w) 0 := by
        rw [hu']; simp only [arr_charge, arr_setArr]; rw [if_neg (by simp)]
      have hFL : arr u' (KFLAG w) 0 = if mat s (FIN sf) 0 k = 0 then 1 else 0 := by
        rw [hu']; simp
      have hcu : u'.cost = s.cost + (k + 1) := by rw [hu']; simp [h2]; ring
      by_cases hz0 : mat s (FIN sf) 0 k = 0
      · refine ⟨u', Runs.seq hz (Runs.branch_neg ?_ (Runs.skip _)), ⟨e', hcu, ?_⟩, hJ0, by rw [hJ1, hlen]⟩
        · rw [eval_I_s]; simp only [AE.ev_eq, AE.ev_rd, AE.ev_lit, hFL, hz0]; simp
        · rw [hFu, hPu]
          rcases h3 with ⟨h3a, h3b⟩ | ⟨h3a, h3b, h3c⟩
          · exact Or.inl ⟨h3a, fun j hj => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
              · exact h3b j hj
              · exact hz0⟩
          · exact Or.inr ⟨h3a, by omega, h3c⟩
      · have q1 := runs_sI (n := n) (inp := inp) (Q := fun _ => False) w (KFOUND w) (.lit 0) (.lit 1) u' u'
          (fun _ h => h.elim) trivial trivial
        have q2 := runs_setI' (n := n) (inp := inp) (KJ w) (KPOS w) (.lit 0) .cv
          (setArr u' (KFOUND w) 0 1)
        simp only [AE.ev_lit, AE.ev_cv] at q1 q2
        have hJ0' : arr (setArr u' (KFOUND w) 0 1) (KJ w) 0 = k := by
          simp only [arr_setArr]; rw [if_neg (by simp)]; exact hJ0
        rw [hJ0'] at q2
        refine ⟨_, Runs.seq hz (Runs.branch_pos ?_ (Runs.seq q1 q2)), ⟨upd (upd e' kFOUND 0 1) kPOS 0 k,
          by simpa using hcu, Or.inr ⟨by simp, by simp, by simpa using hz0⟩⟩, ?_, ?_⟩
        · rw [eval_I_s]; simp only [AE.ev_eq, AE.ev_rd, AE.ev_lit, hFL, hz0]; simp
        · simp only [arr_setArr]; rw [if_neg (by simp), if_neg (by simp)]; exact hJ0
        · simp only [arr_setArr]; rw [if_neg (by simp), if_neg (by simp), hJ1, hlen])
  rw [hlen] at hI
  exact ⟨t, ht, hI.1, hI.2.1, hI.2.2⟩

theorem ev_IQ {Q : ℕ → Prop} {w n : ℕ} {s u : MachineState F} (hag : ∀ κ, Q κ → ∀ i, arr u κ i = arr s κ i)
    {e : AE} (he : e.okc Q) : (I w e).eval n u.indices = e.ev s.indices 0 := by
  rw [eval_I_s]; exact AE.ev_congrc hag _ 0 e he

theorem leafFound_spec (w sf : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (u : MachineState F) (σ B pos : ℕ)
    (hσ : arr u (KSIDE w) 0 = σ) (hB : arr u (KBIG w) 0 = B) (hpos : arr u (KPOS w) 0 = pos)
    (hnz : mat u (FIN sf) 0 pos ≠ 0) :
    Runs n inp (leafFound w sf) u
      (setMat (charge (setMat (setArr (setArr (setArr u (KR w) σ 1) (KROWS w) (σ * B) 0) (KCOLS w) (σ * B) pos)
        (FINV sf) (σ * B) 0 (mat u (FIN sf) 0 pos)⁻¹) 1 1) (FDET sf) σ 0 (mat u (FIN sf) 0 pos)) := by
  let Q : ℕ → Prop := fun κ => κ = KSIDE w ∨ κ = KBIG w ∨ κ = KPOS w
  have hS : (eS0 w).ev u.indices 0 = σ := by simpa [eS0] using hσ
  have hBv : (eB w).ev u.indices 0 = B := by simp only [eB, AE.ev_rd, AE.ev_lit]; exact hB
  have hSB : (AE.mul (eS0 w) (eB w)).ev u.indices 0 = σ * B := by
    simp only [AE.ev_mul, hS, hBv]
  have hP : (ePOS w).ev u.indices 0 = pos := by simpa [ePOS] using hpos
  have okS : (eS0 w).okc Q := ⟨Or.inl rfl, trivial⟩
  have okSB : (AE.mul (eS0 w) (eB w)).okc Q := ⟨okS, Or.inr (Or.inl rfl), trivial⟩
  have okP : (ePOS w).okc Q := ⟨Or.inr (Or.inr rfl), trivial⟩
  have agQ : ∀ (v : MachineState F) (κ i x : ℕ), κ = KR w ∨ κ = KROWS w ∨ κ = KCOLS w →
      (∀ κ', Q κ' → ∀ i', arr v κ' i' = arr u κ' i') →
      ∀ κ', Q κ' → ∀ i', arr (setArr v κ i x) κ' i' = arr u κ' i' := by
    intro v κ i x hκ hv κ' hκ' i'
    simp only [arr_setArr]
    rw [if_neg (by rintro ⟨rfl, -⟩; simp only [Q, KR, KROWS, KCOLS, KSIDE, KBIG, KPOS] at hκ hκ'; omega)]
    exact hv κ' hκ' i'
  have ag0 : ∀ κ', Q κ' → ∀ i', arr u κ' i' = arr u κ' i' := fun _ _ _ => rfl
  have q1 := runs_sI (n := n) (inp := inp) w (KR w) (eS0 w) (.lit 1) u u ag0 okS trivial
  rw [hS, AE.ev_lit] at q1
  have ag1 := agQ u (KR w) σ 1 (Or.inl rfl) ag0
  have q2 := runs_sI (n := n) (inp := inp) w (KROWS w) (.mul (eS0 w) (eB w)) (.lit 0) u _ ag1 okSB trivial
  rw [hSB, AE.ev_lit] at q2
  have ag2 := agQ _ (KROWS w) (σ * B) 0 (Or.inr (Or.inl rfl)) ag1
  have q3 := runs_sI (n := n) (inp := inp) w (KCOLS w) (.mul (eS0 w) (eB w)) (ePOS w) u _ ag2 okSB okP
  rw [hSB, hP] at q3
  have ag3 := agQ _ (KCOLS w) (σ * B) pos (Or.inr (Or.inr rfl)) ag2
  set v3 := setArr (setArr (setArr u (KR w) σ 1) (KROWS w) (σ * B) 0) (KCOLS w) (σ * B) pos
  have hmv : mat v3 (FIN sf) 0 pos = mat u (FIN sf) 0 pos := rfl
  have q4 := runs_inverse (n := n) (inp := inp) (Kl w (FINV sf)) (I w (.mul (eS0 w) (eB w))) (Kl w 0)
    (Kl w (FIN sf)) (Kl w 0) (I w (ePOS w)) v3 (by
      simp only [eval_Kl]; rw [ev_IQ ag3 okP, hP, hmv]; exact hnz)
  simp only [eval_Kl] at q4
  rw [ev_IQ ag3 okP, ev_IQ ag3 okSB, hP, hSB, hmv] at q4
  set v4 := charge (setMat v3 (FINV sf) (σ * B) 0 (mat u (FIN sf) 0 pos)⁻¹) 1 1
  have ag4 : ∀ κ', Q κ' → ∀ i', arr v4 κ' i' = arr u κ' i' := fun κ' h i' => ag3 κ' h i'
  have q5 := runs_copy (n := n) (inp := inp) (Kl w (FDET sf)) (I w (eS0 w)) (Kl w 0) (Kl w (FIN sf)) (Kl w 0)
    (I w (ePOS w)) v4
  simp only [eval_Kl] at q5
  rw [ev_IQ ag4 okP, ev_IQ ag4 okS, hP, hS] at q5
  have hmv4 : mat v4 (FIN sf) 0 pos = mat u (FIN sf) 0 pos := by
    simp only [v4, mat_charge, mat_setMat]
    rw [if_neg (by simp only [FIN, FINV]; omega)]; exact hmv
  rw [hmv4] at q5
  exact Runs.seq q1 (Runs.seq q2 (Runs.seq q3 (Runs.seq q4 q5)))

theorem leafNone_spec (w sf : ℕ) (u : MachineState F) (σ : ℕ) (hσ : arr u (KSIDE w) 0 = σ) :
    Runs n inp (leafNone w sf) u (setMat (setArr u (KR w) σ 0) (FDET sf) σ 0 1) := by
  let Q : ℕ → Prop := fun κ => κ = KSIDE w
  have hS : (eS0 w).ev u.indices 0 = σ := by simpa [eS0] using hσ
  have okS : (eS0 w).okc Q := ⟨rfl, trivial⟩
  have q1 := runs_sI (n := n) (inp := inp) w (KR w) (eS0 w) (.lit 0) u u (fun _ _ _ => rfl) okS trivial
  rw [hS, AE.ev_lit] at q1
  have ag1 : ∀ κ', Q κ' → ∀ i', arr (setArr u (KR w) σ 0) κ' i' = arr u κ' i' := by
    intro κ' h i'; simp only [Q] at h; subst h; simp
  have q2 := runs_const (n := n) (inp := inp) (Kl w (FDET sf)) (I w (eS0 w)) (Kl w 0) (1 : F)
    (setArr u (KR w) σ 0)
  simp only [eval_Kl] at q2
  rw [ev_IQ ag1 okS, hS] at q2
  exact Runs.seq q1 q2

theorem leaf_spec (w sf H C0 B : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hBdef : B = 2 ^ H + C0 + 1)
    (s : MachineState F) (hp : Pre w H C0 B 0 s) :
    ∃ t, Runs n inp (leaf w sf) s t ∧ arr t (KLV w) 0 = 1 ∧
      RMValid (InM sf B s 0) (2 ^ 0) (arr s (KC w) 0) (Res w sf B t (2 * 0 + arr s (KSIDE w) 0)) ∧
      WIn (AF sf B 0 (arr s (KSIDE w) 0)) (AI w B 0 (arr s (KSIDE w) 0)) s t ∧
      t.cost ≤ s.cost + (C0 + 2) := by
  obtain ⟨⟨hH, hB, hpow⟩, hlv, hph, hle, hcle, hside, hfr⟩ := hp
  have hBpos : 0 < B := by rw [hBdef]; exact Nat.succ_pos _
  have q0 := runs_sI (n := n) (inp := inp) (Q := fun _ => False) w (KFOUND w) (.lit 0) (.lit 0) s s
    (fun _ h => h.elim) trivial trivial
  simp only [AE.ev_lit] at q0
  obtain ⟨t2, r2, e2, c2, hf⟩ := leafScan_spec (n := n) (inp := inp) w sf hw (setArr s (KFOUND w) 0 0)
    (arr s (KC w) 0) (by simp) (by simp)
  have hσ2 : arr t2 (KSIDE w) 0 = arr s (KSIDE w) 0 := by
    rw [e2.frI _ (by simp only [KFLAG, KFOUND, KPOS, KJ, KSIDE]; omega)]; simp
  have hB2 : arr t2 (KBIG w) 0 = B := by
    rw [e2.frI _ (by simp only [KFLAG, KFOUND, KPOS, KJ, KBIG]; omega)]; simpa using hB
  have hm2 : ∀ κ i j, mat t2 κ i j = mat s κ i j := fun κ i j => e2.frF κ id i j
  have hw0 : WIn (AF sf B 0 (arr s (KSIDE w) 0)) (AI w B 0 (arr s (KSIDE w) 0)) s t2 :=
    (win_setArr _ _ _ _ (by unfold AI; left; simp) (by simp [KCTR])).trans
      (win_idx e2 (fun κ hκ x => by
        unfold AI; left; simp only [KFLAG, KFOUND, KPOS, KJ] at hκ; omega))
  set σ := arr s (KSIDE w) 0 with hσdef
  set C := arr s (KC w) 0 with hCdef
  have hInM : ∀ j, InM sf B s 0 0 j = mat s (FIN sf) 0 j := by intro j; simp [InM]
  rw [show 2 * 0 + σ = σ by ring]
  rcases hf with ⟨hF0, hz⟩ | ⟨hF1, hpos, hnz⟩
  ·
    have hb := leafNone_spec (n := n) (inp := inp) w sf t2 σ hσ2
    have hc : (I w (.rd (KFOUND w) (.lit 0))).eval n t2.indices = 0 := by rw [eval_I_s]; simpa using hF0
    set t3 := setMat (setArr t2 (KR w) σ 0) (FDET sf) σ 0 1
    have q4 := runs_sI (n := n) (inp := inp) (Q := fun _ => False) w (KLV w) (.lit 0) (.lit 1) t3 t3
      (fun _ h => h.elim) trivial trivial
    simp only [AE.ev_lit] at q4
    refine ⟨_, Runs.seq q0 (Runs.seq r2 (Runs.seq (Runs.branch_neg hc hb) q4)), by simp, ?_, ?_, ?_⟩
    · refine rm_leaf_none _ _ _ (by simp [Res, t3]) (by simp [Res, t3]) (fun j hj => ?_)
      rw [hInM]; exact hz j hj
    · refine hw0.trans ((win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KR, KROWS, KCOLS, KLV]; omega)).trans
        ((win_setMat _ _ _ _ _ (by unfold AF; simp)).trans
        (win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KR, KROWS, KCOLS, KLV]; omega))))
    · simp only [setArr_cost, t3, setMat_cost, c2]; omega
  ·
    set pos := arr t2 (KPOS w) 0
    have hb := leafFound_spec (n := n) (inp := inp) w sf hw hsf t2 σ B pos hσ2 hB2 rfl
      (by rw [hm2]; exact hnz)
    have hc : (I w (.rd (KFOUND w) (.lit 0))).eval n t2.indices ≠ 0 := by
      rw [eval_I_s]; simp only [AE.ev_rd, AE.ev_lit]; rw [hF1]; simp
    set x := mat t2 (FIN sf) 0 pos
    set t3 := setMat (charge (setMat (setArr (setArr (setArr t2 (KR w) σ 1) (KROWS w) (σ * B) 0)
      (KCOLS w) (σ * B) pos) (FINV sf) (σ * B) 0 x⁻¹) 1 1) (FDET sf) σ 0 x
    have q4 := runs_sI (n := n) (inp := inp) (Q := fun _ => False) w (KLV w) (.lit 0) (.lit 1) t3 t3
      (fun _ h => h.elim) trivial trivial
    simp only [AE.ev_lit] at q4
    have hx : x = InM sf B s 0 0 pos := by rw [hInM]; exact hm2 _ _ _
    refine ⟨_, Runs.seq q0 (Runs.seq r2 (Runs.seq (Runs.branch_pos hc hb) q4)), by simp, ?_, ?_, ?_⟩
    · refine rm_leaf_some _ _ pos hpos (by rw [← hx]; show mat t2 (FIN sf) 0 pos ≠ 0; rw [hm2]; exact hnz) _ (by simp [Res, t3])
        (by simp [Res, t3]) (by simp [Res, t3]) ?_ ?_
      · simp only [Res, t3, mat_setArr, mat_setMat, mat_charge]; simp [hx]
      · simp only [Res, t3, mat_setArr, mat_setMat]; simp [hx]
    · have hσB : σ * B / B = σ := by rw [Nat.mul_div_cancel _ hBpos]
      refine hw0.trans ((win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KR, KROWS, KCOLS, KLV]; omega)).trans
        ((win_setArr _ _ _ _ (by unfold AI; simp [hσB]) (by simp only [KCTR, KR, KROWS, KCOLS, KLV]; omega)).trans
        ((win_setArr _ _ _ _ (by unfold AI; simp [hσB]) (by simp only [KCTR, KR, KROWS, KCOLS, KLV]; omega)).trans
        ((win_setMat _ _ _ _ _ (by unfold AF; simp [hσB])).trans
        ((win_charge _ _ _).trans
        ((win_setMat _ _ _ _ _ (by unfold AF; simp)).trans
        (win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KR, KROWS, KCOLS, KLV]; omega))))))))
    · simp only [setArr_cost, t3, setMat_cost, charge_cost, c2]; omega

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem compScan_spec (w : ℕ) (hw : 10 ≤ w) (s : MachineState F) (C LB : ℕ)
    (hC : (I w (eCL w)).eval n s.indices = C) (hLB : arr s (KLV w) 0 * arr s (KBIG w) 0 = LB)
    (hcnt : arr s (KCNT w) 0 = 0) :
    ∃ t, Runs n inp (forLoop (KJ w) (I w (eCL w))
        (.branch (I w (.eq (.rd (KMARK w) .cv) (.lit 0)))
          (.sequence (sI w (KCOMP w) (.add (eLB w) (eCNT w)) .cv)
            (sI w (KCNT w) (.lit 0) (.add (eCNT w) (.lit 1)))) .skip)) s t ∧
      Eff (fun _ => False) (fun κ => κ = KCOMP w ∨ κ = KCNT w ∨ κ = KJ w) s t ∧ t.cost = s.cost ∧
      arr t (KCNT w) 0 = ((range C).filter (fun j => arr s (KMARK w) j = 0)).card ∧
      (∀ a < arr t (KCNT w) 0, arr t (KCOMP w) (LB + a) < C ∧ arr s (KMARK w) (arr t (KCOMP w) (LB + a)) = 0) ∧
      (∀ a b, a < b → b < arr t (KCNT w) 0 → arr t (KCOMP w) (LB + a) < arr t (KCOMP w) (LB + b)) ∧
      (∀ i, (i < LB ∨ LB + C ≤ i) → arr t (KCOMP w) i = arr s (KCOMP w) i) := by
  let KI : ℕ → Prop := fun κ => κ = KCOMP w ∨ κ = KCNT w ∨ κ = KJ w
  have kCOMP : KI (KCOMP w) := Or.inl rfl
  have kCNT : KI (KCNT w) := Or.inr (Or.inl rfl)
  have kJ : KI (KJ w) := Or.inr (Or.inr rfl)
  have hctr : ∀ κ, KI κ → κ ≠ KCTR := by
    intro κ h; simp only [KI, KCOMP, KCNT, KJ, KCTR] at h ⊢; omega
  have upd : ∀ {u : MachineState F} {κ : ℕ}, Eff (fun _ => False) KI s u → KI κ → ∀ x v,
      Eff (fun _ => False) KI s (setArr u κ x v) := fun h1 hκ x v =>
    (h1.trans (Eff.setArr _ _ x v (hctr _ hκ))).mono (fun _ h => h.elim id id)
      (fun κ' h => by rcases h with h | h; exact h; rw [h]; exact hκ)
  have hmark : ∀ {u : MachineState F}, Eff (fun _ => False) KI s u → ∀ i, arr u (KMARK w) i = arr s (KMARK w) i :=
    fun h i => h.frI _ (by simp only [KI, KCOMP, KCNT, KJ, KMARK]; omega) i
  let Z : ℕ → Finset ℕ := fun k => (range k).filter (fun j => arr s (KMARK w) j = 0)
  let Inv : ℕ → MachineState F → Prop := fun k u =>
    Eff (fun _ => False) KI s u ∧ u.cost = s.cost ∧ arr u (KCNT w) 0 = (Z k).card ∧
      (∀ a < arr u (KCNT w) 0, arr u (KCOMP w) (LB + a) < k ∧ arr s (KMARK w) (arr u (KCOMP w) (LB + a)) = 0) ∧
      (∀ a b, a < b → b < arr u (KCNT w) 0 → arr u (KCOMP w) (LB + a) < arr u (KCOMP w) (LB + b)) ∧
      (∀ i, (i < LB ∨ LB + k ≤ i) → arr u (KCOMP w) i = arr s (KCOMP w) i)
  have hZle : ∀ k, (Z k).card ≤ k := fun k => (card_filter_le _ _).trans (card_range k).le
  have hstab : ∀ k u x v, Inv k u → Inv k (setArr u (KJ w) x v) := by
    intro k u x v ⟨h1, h2, h3, h4, h5, h6⟩
    have a1 : ∀ i, arr (setArr u (KJ w) x v) (KCOMP w) i = arr u (KCOMP w) i := by intro i; simp
    have a2 : arr (setArr u (KJ w) x v) (KCNT w) 0 = arr u (KCNT w) 0 := by simp
    refine ⟨upd h1 kJ x v, by simpa using h2, by rw [a2]; exact h3, ?_, ?_, ?_⟩
    · intro a ha; rw [a2] at ha; rw [a1]; exact h4 a ha
    · intro a b hab hb; rw [a2] at hb; rw [a1, a1]; exact h5 a b hab hb
    · intro i hi; rw [a1]; exact h6 i hi
  obtain ⟨t, ht, hI⟩ := for1_gen (n := n) (inp := inp) (KJ w) (I w (eCL w))
    (.branch (I w (.eq (.rd (KMARK w) .cv) (.lit 0)))
          (.sequence (sI w (KCOMP w) (.add (eLB w) (eCNT w)) .cv)
            (sI w (KCNT w) (.lit 0) (.add (eCNT w) (.lit 1)))) .skip) s Inv hstab
    ⟨(Eff.refl s).mono (fun _ h => h) (fun _ h => h.elim), rfl, by rw [hcnt]; simp only [Z, range_zero, filter_empty, card_empty],
      fun a ha => by rw [hcnt] at ha; omega, fun a b _ hb => by rw [hcnt] at hb; omega,
      fun i _ => rfl⟩
    (by
      intro k hk u ⟨h1, h2, h3, h4, h5, h6⟩ hu0 hu1
      rw [hC] at hk hu1
      have hmk : arr u (KMARK w) k = arr s (KMARK w) k := hmark h1 k
      have hLBu : arr u (KLV w) 0 * arr u (KBIG w) 0 = LB := by
        rw [h1.frI _ (by simp only [KI, KCOMP, KCNT, KJ, KLV]; omega),
          h1.frI _ (by simp only [KI, KCOMP, KCNT, KJ, KBIG]; omega), hLB]
      have hcond : (I w (.eq (.rd (KMARK w) .cv) (.lit 0))).eval n u.indices =
          if arr s (KMARK w) k = 0 then 1 else 0 := by
        rw [eval_I_s]; simp only [AE.ev_eq, AE.ev_rd, AE.ev_cv, AE.ev_lit, hu0, hmk]
      have hZs : (Z (k + 1)).card = if arr s (KMARK w) k = 0 then (Z k).card + 1 else (Z k).card := by
        simp only [Z, range_add_one, filter_insert]
        split_ifs with h
        · rw [card_insert_of_notMem (by simp only [mem_filter, mem_range]; omega)]
        · rfl
      by_cases hm0 : arr s (KMARK w) k = 0
      ·
        set c := arr u (KCNT w) 0 with hc
        have q1 := runs_setI' (n := n) (inp := inp) (KJ w) (KCOMP w) (.add (eLB w) (eCNT w)) .cv u
        simp only [AE.ev_add, eLB, eLV, eB, eCNT, AE.ev_mul, AE.ev_rd, AE.ev_lit, AE.ev_cv, hu0] at q1
        rw [hLBu] at q1
        have q2 := runs_setI' (n := n) (inp := inp) (KJ w) (KCNT w) (.lit 0) (.add (eCNT w) (.lit 1))
          (setArr u (KCOMP w) (LB + c) k)
        simp only [AE.ev_add, eCNT, AE.ev_rd, AE.ev_lit, arr_setArr] at q2
        rw [if_neg (by simp)] at q2
        have hcZ : c = (Z k).card := h3
        have hck : c ≤ k := hcZ ▸ hZle k
        have vC : arr (setArr (setArr u (KCOMP w) (LB + c) k) (KCNT w) 0 (c + 1)) (KCNT w) 0 = c + 1 := by simp
        have vCOMP : ∀ i, arr (setArr (setArr u (KCOMP w) (LB + c) k) (KCNT w) 0 (c + 1)) (KCOMP w) i =
            if i = LB + c then k else arr u (KCOMP w) i := by
          intro i; simp only [arr_setArr]; rw [if_neg (by simp)]; simp
        refine ⟨_, Runs.branch_pos (by rw [hcond, if_pos hm0]; simp) (Runs.seq q1 q2),
          ⟨upd (upd h1 kCOMP _ _) kCNT _ _, by simpa using h2, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rw [vC, hZs, if_pos hm0, ← hcZ]
        · intro a ha
          rw [vC] at ha
          rw [vCOMP]
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha | rfl
          · rw [if_neg (by omega)]
            obtain ⟨h4a, h4b⟩ := h4 a ha
            exact ⟨by omega, h4b⟩
          · rw [if_pos rfl]; exact ⟨by omega, hm0⟩
        · intro a b hab hb
          rw [vC] at hb
          rw [vCOMP, vCOMP, if_neg (by omega)]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
          · rw [if_neg (by omega)]; exact h5 a b hab hb
          · rw [if_pos rfl]; exact (h4 a hab).1
        · intro i hi
          rw [vCOMP, if_neg (by omega)]
          exact h6 i (by omega)
        · simp only [arr_setArr]; rw [if_neg (by simp), if_neg (by simp)]; exact hu0
        · simp only [arr_setArr]; rw [if_neg (by simp), if_neg (by simp), hu1, hC]
      ·
        refine ⟨u, Runs.branch_neg (by rw [hcond, if_neg hm0]) (Runs.skip _),
          ⟨h1, h2, by rw [hZs, if_neg hm0]; exact h3, fun a ha => ⟨(h4 a ha).1.trans (Nat.lt_succ_self k),
            (h4 a ha).2⟩, h5, fun i hi => h6 i (by omega)⟩, hu0, by rw [hu1, hC]⟩)
  rw [hC] at hI
  exact ⟨t, ht, hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩

theorem card_compl_image (C r1 : ℕ) (cols : ℕ → ℕ) (hcl : ∀ a < r1, cols a < C)
    (hci : ∀ a < r1, ∀ b < r1, cols a = cols b → a = b) :
    ((range C).filter (fun j => ∀ b < r1, cols b ≠ j)).card + r1 = C := by
  have h1 := card_filter_add_card_filter_not (s := range C) (fun j => ∀ b < r1, cols b ≠ j)
  have h2 : (range C).filter (fun j => ¬ ∀ b < r1, cols b ≠ j) = (range r1).image cols := by
    ext j; simp only [mem_filter, mem_range, mem_image]; push Not
    constructor
    · rintro ⟨-, b, hb, rfl⟩; exact ⟨b, hb, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact ⟨hcl b hb, b, hb, rfl⟩
  have h3 : ((range r1).image cols).card = r1 := by
    rw [card_image_of_injOn (fun a ha b hb h => hci a (mem_range.mp ha) b (mem_range.mp hb) h), card_range]
  rw [h2, h3, card_range] at h1; exact h1

theorem ph1idx_spec (w : ℕ) (hw : 10 ≤ w) (s : MachineState F) (L B C r1 : ℕ)
    (hlv : arr s (KLV w) 0 = L + 1) (hB : arr s (KBIG w) 0 = B) (hC : arr s (KC w) (L + 1) = C)
    (hr1 : arr s (KR w) (2 * L) = r1)
    (hcl : ∀ a < r1, arr s (KCOLS w) (2 * L * B + a) < C)
    (hci : ∀ a < r1, ∀ b < r1, arr s (KCOLS w) (2 * L * B + a) = arr s (KCOLS w) (2 * L * B + b) → a = b) :
    ∃ t, Runs n inp (ph1idx w) s t ∧
      Eff (fun _ => False) (fun κ => κ = KMARK w ∨ κ = KJ w ∨ κ = KCNT w ∨ κ = KCOMP w) s t ∧
      t.cost = s.cost ∧ arr t (KCNT w) 0 + r1 = C ∧
      (∀ a < arr t (KCNT w) 0, arr t (KCOMP w) ((L + 1) * B + a) < C) ∧
      (∀ a < arr t (KCNT w) 0, ∀ b < r1, arr t (KCOMP w) ((L + 1) * B + a) ≠ arr s (KCOLS w) (2 * L * B + b)) ∧
      (∀ a < arr t (KCNT w) 0, ∀ b < arr t (KCNT w) 0,
        arr t (KCOMP w) ((L + 1) * B + a) = arr t (KCOMP w) ((L + 1) * B + b) → a = b) ∧
      (∀ i, (i < (L + 1) * B ∨ (L + 1) * B + C ≤ i) → arr t (KCOMP w) i = arr s (KCOMP w) i) := by

  have hlen1 : (I w (eCL w)).eval n s.indices = C := by
    rw [eval_I_s]; simp only [eCL, eLV, AE.ev_rd, AE.ev_lit]; rw [hlv, hC]
  obtain ⟨t1, r1', m1, -, e1, c1⟩ := genLoop_spec (n := n) (inp := inp) (KJ w) (KMARK w) (I w (eCL w))
    .cv (.lit 0) s (fun _ => False) (fun _ h => h.elim) trivial trivial (by simp) (by simp [KCTR])
    (by simp [KCTR]) (fun j _ j' _ h => by simpa using h)
  rw [hlen1] at m1
  simp only [AE.ev_cv, AE.ev_lit] at m1
  have f1 : ∀ κ, κ ≠ KMARK w → κ ≠ KJ w → ∀ i, arr t1 κ i = arr s κ i :=
    fun κ h1 h2 i => e1.frI κ (fun h => h.elim h1 h2) i

  have hlen2 : (I w (eR1 w)).eval n t1.indices = r1 := by
    rw [eval_I_s]; simp only [eR1, eQl, eL, eLV, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub]
    rw [f1 (KLV w) (by simp) (by simp), hlv, Nat.add_sub_cancel, f1 (KR w) (by simp) (by simp), hr1]
  have hd2 : ∀ j, (AE.rd (KCOLS w) (.add (eQlB w) .cv)).ev t1.indices j = arr s (KCOLS w) (2 * L * B + j) := by
    intro j
    simp only [eQlB, eQl, eL, eLV, eB, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub, AE.ev_add, AE.ev_cv]
    rw [f1 (KLV w) (by simp) (by simp), f1 (KBIG w) (by simp) (by simp), f1 (KCOLS w) (by simp) (by simp), hlv, hB,
      Nat.add_sub_cancel]
  obtain ⟨t2, r2', m2, m2', e2, c2⟩ := genLoop_spec (n := n) (inp := inp) (KJ w) (KMARK w) (I w (eR1 w))
    (.rd (KCOLS w) (.add (eQlB w) .cv)) (.lit 1) t1 (fun κ => κ = KCOLS w ∨ κ = KLV w ∨ κ = KBIG w)
    (by intro κ h; simp only [KCOLS, KLV, KBIG, KMARK, KJ] at h ⊢; omega)
    (by simp [AE.ok, eQlB, eQl, eL, eLV, eB]) trivial
    (by simp) (by simp [KCTR]) (by simp [KCTR])
    (fun j hj j' hj' h => by rw [hlen2] at hj hj'; rw [hd2, hd2] at h; exact hci j hj j' hj' h)
  rw [hlen2] at m2 m2'
  simp only [hd2, AE.ev_lit] at m2 m2'
  have f2 : ∀ κ, κ ≠ KMARK w → κ ≠ KJ w → ∀ i, arr t2 κ i = arr s κ i :=
    fun κ h1 h2 i => (e2.frI κ (fun h => h.elim h1 h2) i).trans (f1 κ h1 h2 i)

  have hmark : ∀ j < C, (arr t2 (KMARK w) j = 0 ↔ ∀ b < r1, arr s (KCOLS w) (2 * L * B + b) ≠ j) := by
    intro j hj
    by_cases h : ∃ b < r1, arr s (KCOLS w) (2 * L * B + b) = j
    · obtain ⟨b, hb, rfl⟩ := h
      rw [m2 b hb]; simp only [one_ne_zero, false_iff]; push Not; exact ⟨b, hb, rfl⟩
    · push Not at h
      rw [m2' j h, m1 j hj]; simp only [true_iff]; exact h

  have q3 := runs_sI (n := n) (inp := inp) (Q := fun _ => False) w (KCNT w) (.lit 0) (.lit 0) t2 t2
    (fun _ h => h.elim) trivial trivial
  simp only [AE.ev_lit] at q3
  set t3 := setArr t2 (KCNT w) 0 0
  have f3 : ∀ κ, κ ≠ KMARK w → κ ≠ KJ w → κ ≠ KCNT w → ∀ i, arr t3 κ i = arr s κ i := by
    intro κ h1 h2 h3 i; simp only [t3, arr_setArr]; rw [if_neg (fun h => h3 h.1)]; exact f2 κ h1 h2 i

  obtain ⟨t4, r4, e4, c4, hc4, hl4, hm4, hu4⟩ := compScan_spec (n := n) (inp := inp) w hw t3 C ((L + 1) * B)
    (by rw [eval_I_s]; simp only [eCL, eLV, AE.ev_rd, AE.ev_lit]
        rw [f3 (KLV w) (by simp) (by simp) (by simp), hlv, f3 (KC w) (by simp) (by simp) (by simp), hC])
    (by rw [f3 (KLV w) (by simp) (by simp) (by simp), f3 (KBIG w) (by simp) (by simp) (by simp), hlv, hB])
    (by simp [t3])
  have hmk3 : ∀ j, arr t3 (KMARK w) j = arr t2 (KMARK w) j := by intro j; simp [t3]
  refine ⟨t4, Runs.seq r1' (Runs.seq r2' (Runs.seq q3 r4)), ?_, ?_, ?_, fun a ha => (hl4 a ha).1, ?_, ?_, ?_⟩
  · refine (((e1.trans e2).trans (Eff.setArr t2 _ 0 0 (by simp [KCTR]))).trans e4).mono
      (fun _ h => by rcases h with ((h | h) | h) | h <;> exact h.elim) (fun κ h => by
        rcases h with ((h | h) | h) | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases h with h | h | h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h))
  · rw [c4]; simp only [t3, setArr_cost]; rw [c2, c1]
  · rw [hc4]
    have : (range C).filter (fun j => arr t3 (KMARK w) j = 0) =
        (range C).filter (fun j => ∀ b < r1, arr s (KCOLS w) (2 * L * B + b) ≠ j) := by
      ext j; simp only [mem_filter, mem_range, hmk3]
      constructor
      · rintro ⟨hj, h⟩; exact ⟨hj, (hmark j hj).1 h⟩
      · rintro ⟨hj, h⟩; exact ⟨hj, (hmark j hj).2 h⟩
    rw [this]; exact card_compl_image C r1 _ hcl hci
  · intro a ha b hb heq
    obtain ⟨h1, h2⟩ := hl4 a ha
    rw [hmk3, hmark _ h1] at h2
    exact h2 b hb heq.symm
  · intro a ha b hb heq
    rcases lt_trichotomy a b with h | h | h
    · have := hm4 a b h hb; omega
    · exact h
    · have := hm4 b a h ha; omega
  · intro i hi
    rw [hu4 i hi, f3 (KCOMP w) (by simp) (by simp) (by simp)]

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem ph1fld_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (u0 : MachineState F) (L B m C r1 c' σ : ℕ)
    (hlv : arr u0 (KLV w) 0 = L + 1) (hB : arr u0 (KBIG w) 0 = B) (hpow : arr u0 (KPOW w) L = m)
    (hC : arr u0 (KC w) (L + 1) = C) (hr1 : arr u0 (KR w) (2 * L) = r1) (hcnt : arr u0 (KCNT w) 0 = c')
    (hmB : m < B) (hBpos : 0 < B)
    (hcols : ∀ b < r1, arr u0 (KCOLS w) (2 * L * B + b) < C)
    (hrows : ∀ a < r1, arr u0 (KROWS w) (2 * L * B + a) < m)
    (hcomp : ∀ j < c', arr u0 (KCOMP w) ((L + 1) * B + j) < C) (hfr : Fresh u0) :
    ∃ t, Runs n inp (ph1fld M nₘ w sf) u0 t ∧
      (∀ p < m, ∀ q < r1, mat t (FX sf) ((L + 1) * B + p) q =
        ∑ k ∈ range r1, mat u0 (FIN sf) ((L + 1) * B + (m + p)) (arr u0 (KCOLS w) (2 * L * B + k)) *
          mat u0 (FINV sf) (2 * L * B + k) q) ∧
      (∀ p < m, ∀ q < c', mat t (FIN sf) (L * B + p) q =
        mat u0 (FIN sf) ((L + 1) * B + (m + p)) (arr u0 (KCOMP w) ((L + 1) * B + q)) -
        ∑ a ∈ range r1, mat t (FX sf) ((L + 1) * B + p) a *
          mat u0 (FIN sf) ((L + 1) * B + arr u0 (KROWS w) (2 * L * B + a)) (arr u0 (KCOMP w) ((L + 1) * B + q))) ∧
      Eff (fun κ => sf + 10 ≤ κ ∨ κ = KBUF ∨ κ = KOBUF ∨ κ = FX sf ∨ κ = FIN sf)
        (fun κ => w + 40 ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) u0 t ∧
      WIn (AF sf B (L + 1) σ) (AI w B (L + 1) σ) u0 t ∧
      (t.cost : ℝ) ≤ u0.cost + rmK Cₘ nₘ * fb ω m r1 r1 + rmK Cₘ nₘ * fb ω m r1 c' + ((m * c' : ℕ) : ℝ) := by

  have vM : (eM w).ev u0.indices 0 = m := by
    simp only [eM, eL, eLV, AE.ev_rd, AE.ev_lit, AE.ev_sub]; rw [hlv, Nat.add_sub_cancel, hpow]
  have vCL : (eCL w).ev u0.indices 0 = C := by
    simp only [eCL, eLV, AE.ev_rd, AE.ev_lit]; rw [hlv, hC]
  have vLB : (eLB w).ev u0.indices 0 = (L + 1) * B := by
    simp only [eLB, eLV, eB, AE.ev_rd, AE.ev_lit, AE.ev_mul]; rw [hlv, hB]
  have vL0B : (eL0B w).ev u0.indices 0 = L * B := by
    simp only [eL0B, eL, eLV, eB, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub]; rw [hlv, hB, Nat.add_sub_cancel]
  have vQlB : (eQlB w).ev u0.indices 0 = 2 * L * B := by
    simp only [eQlB, eQl, eL, eLV, eB, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub]; rw [hlv, hB, Nat.add_sub_cancel]
  have vR1 : (eR1 w).ev u0.indices 0 = r1 := by
    simp only [eR1, eQl, eL, eLV, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub]; rw [hlv, Nat.add_sub_cancel, hr1]
  have vCNT : (eCNT w).ev u0.indices 0 = c' := by
    simp only [eCNT, AE.ev_rd, AE.ev_lit]; exact hcnt
  have vLBM : (AE.add (eLB w) (eM w)).ev u0.indices 0 = (L + 1) * B + m := by
    simp only [AE.ev_add]; rw [vLB, vM]
  have oM : (eM w).okc (PK w) := by simp [AE.okc, eM, eL, eLV, PK]
  have oCL : (eCL w).okc (PK w) := by simp [AE.okc, eCL, eLV, PK]
  have oLB : (eLB w).okc (PK w) := by simp [AE.okc, eLB, eLV, eB, PK]
  have oL0B : (eL0B w).okc (PK w) := by simp [AE.okc, eL0B, eL, eLV, eB, PK]
  have oQlB : (eQlB w).okc (PK w) := by simp [AE.okc, eQlB, eQl, eL, eLV, eB, PK]
  have oR1 : (eR1 w).okc (PK w) := by simp [AE.okc, eR1, eQl, eL, eLV, PK]
  have oCNT : (eCNT w).okc (PK w) := by simp [AE.okc, eCNT, PK]
  have oLBM : (AE.add (eLB w) (eM w)).okc (PK w) := ⟨oLB, oM⟩
  have hkw : ∀ k, ¬ Kw (WS w) k → True := fun _ _ => trivial

  obtain ⟨u1, r1', v1, e1, a1, c1⟩ := mcopy_step (n := n) (inp := inp) w hw (TT sf 0) (FIN sf) (eM w) (eCL w)
    (.lit 0) (.lit 0) (.add (eLB w) (eM w)) (.lit 0) u0 u0 (IAg.refl w u0) oM oCL trivial trivial oLBM trivial
    (by simp)
  simp only [vM, vCL, vLBM, AE.ev_lit] at v1
  have hT0 : ∀ p < m, ∀ q < C, mat u1 (TT sf 0) p q = mat u0 (FIN sf) ((L + 1) * B + (m + p)) q := by
    intro p hp q hq; rw [v1, if_pos ⟨by omega, by omega, by omega, by omega⟩]
    congr 1 <;> omega

  obtain ⟨u2, r2', v2, e2, a2, c2⟩ := mselC_step (n := n) (inp := inp) w hw (TT sf 1) (TT sf 0) (KCOLS w)
    (eM w) (eR1 w) (eQlB w) u0 u1 a1 oM oR1 oQlB (by simp) (by simp [Kw])
  simp only [vM, vR1, vQlB] at v2
  have hT1 : ∀ p < m, ∀ q < r1, mat u2 (TT sf 1) p q =
      mat u0 (FIN sf) ((L + 1) * B + (m + p)) (arr u0 (KCOLS w) (2 * L * B + q)) := by
    intro p hp q hq; rw [v2, if_pos ⟨hp, hq⟩, a1 (KCOLS w) (by simp) (by simp), add_comm q]
    exact hT0 p hp _ (hcols q hq)

  obtain ⟨u3, r3', v3, e3, a3, c3⟩ := mcopy_step (n := n) (inp := inp) w hw (TT sf 2) (FINV sf) (eR1 w) (eR1 w)
    (.lit 0) (.lit 0) (eQlB w) (.lit 0) u0 u2 a2 oR1 oR1 trivial trivial oQlB trivial (by simp)
  simp only [vR1, vQlB, AE.ev_lit] at v3
  have hT2 : ∀ p < r1, ∀ q < r1, mat u3 (TT sf 2) p q = mat u0 (FINV sf) (2 * L * B + p) q := by
    intro p hp q hq; rw [v3, if_pos ⟨by omega, by omega, by omega, by omega⟩]
    rw [keepF e2 (κ := FINV sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e1 (κ := FINV sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]
    congr 1 <;> omega
  have hT1' : ∀ p < m, ∀ q < r1, mat u3 (TT sf 1) p q =
      mat u0 (FIN sf) ((L + 1) * B + (m + p)) (arr u0 (KCOLS w) (2 * L * B + q)) := by
    intro p hp q hq; rw [keepF e3 (κ := TT sf 1) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]; exact hT1 p hp q hq

  obtain ⟨u4, r4', v4, e4, a4, c4⟩ := rect_step (n := n) (inp := inp) M hM hω hω3 w sf hw (TT sf 3) (TT sf 1)
    (TT sf 2) (eM w) (eR1 w) (eR1 w) u0 u3 a3 oM oR1 oR1 (by simp) (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, TT, SR]; omega)
    ((e3.fresh (e2.fresh (e1.fresh hfr))))
  simp only [vM, vR1] at v4 c4
  have hT3 : ∀ p < m, ∀ q < r1, mat u4 (TT sf 3) p q =
      ∑ k ∈ range r1, mat u0 (FIN sf) ((L + 1) * B + (m + p)) (arr u0 (KCOLS w) (2 * L * B + k)) *
          mat u0 (FINV sf) (2 * L * B + k) q := by
    intro p hp q hq; rw [v4, if_pos ⟨hp, hq⟩]
    refine sum_congr rfl (fun k hk => ?_)
    rw [hT1' p hp k (mem_range.mp hk), hT2 k (mem_range.mp hk) q hq]

  obtain ⟨u5, r5', v5, e5, a5, c5⟩ := mcopy_step (n := n) (inp := inp) w hw (FX sf) (TT sf 3) (eM w) (eR1 w)
    (eLB w) (.lit 0) (.lit 0) (.lit 0) u0 u4 a4 oM oR1 oLB trivial trivial trivial (by simp)
  simp only [vM, vR1, vLB, AE.ev_lit] at v5
  have hFX5 : ∀ p < m, ∀ q < r1, mat u5 (FX sf) ((L + 1) * B + p) q =
      ∑ k ∈ range r1, mat u0 (FIN sf) ((L + 1) * B + (m + p)) (arr u0 (KCOLS w) (2 * L * B + k)) *
          mat u0 (FINV sf) (2 * L * B + k) q := by
    intro p hp q hq; rw [v5, if_pos ⟨by omega, by omega, by omega, by omega⟩, ← hT3 p hp q hq]
    congr 1 <;> omega

  obtain ⟨u6, r6', v6, e6, a6, c6⟩ := mcopy_step (n := n) (inp := inp) w hw (TT sf 4) (FIN sf) (eM w) (eCL w)
    (.lit 0) (.lit 0) (eLB w) (.lit 0) u0 u5 a5 oM oCL trivial trivial oLB trivial (by simp only [TT, FIN]; omega)
  simp only [vM, vCL, vLB, AE.ev_lit] at v6
  have hFIN5 : ∀ i j, mat u5 (FIN sf) i j = mat u0 (FIN sf) i j := by
    intro i j
    rw [keepF e5 (κ := FIN sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e4 (κ := FIN sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e3 (κ := FIN sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega),
      keepF e2 (κ := FIN sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e1 (κ := FIN sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]
  have hT4 : ∀ p < m, ∀ q < C, mat u6 (TT sf 4) p q = mat u0 (FIN sf) ((L + 1) * B + p) q := by
    intro p hp q hq; rw [v6, if_pos ⟨by omega, by omega, by omega, by omega⟩, hFIN5]
    congr 1 <;> omega

  obtain ⟨u7, r7', v7, e7, a7, c7⟩ := mselR_step (n := n) (inp := inp) w hw (TT sf 5) (TT sf 4) (KROWS w)
    (eR1 w) (eCL w) (eQlB w) u0 u6 a6 oR1 oCL oQlB (by simp) (by simp [Kw])
  simp only [vR1, vCL, vQlB] at v7
  have hT5 : ∀ p < r1, ∀ q < C, mat u7 (TT sf 5) p q =
      mat u0 (FIN sf) ((L + 1) * B + arr u0 (KROWS w) (2 * L * B + p)) q := by
    intro p hp q hq; rw [v7, if_pos ⟨hp, hq⟩, a6 (KROWS w) (by simp) (by simp), add_comm p]
    exact hT4 _ (hrows p hp) q hq

  obtain ⟨u8, r8', v8, e8, a8, c8⟩ := mselC_step (n := n) (inp := inp) w hw (TT sf 6) (TT sf 5) (KCOMP w)
    (eR1 w) (eCNT w) (eLB w) u0 u7 a7 oR1 oCNT oLB (by simp) (by simp [Kw])
  simp only [vR1, vCNT, vLB] at v8
  have hT6 : ∀ p < r1, ∀ q < c', mat u8 (TT sf 6) p q =
      mat u0 (FIN sf) ((L + 1) * B + arr u0 (KROWS w) (2 * L * B + p)) (arr u0 (KCOMP w) ((L + 1) * B + q)) := by
    intro p hp q hq; rw [v8, if_pos ⟨hp, hq⟩, a7 (KCOMP w) (by simp) (by simp), add_comm q]
    exact hT5 p hp _ (hcomp q hq)

  have hT3' : ∀ p q, mat u8 (TT sf 3) p q = mat u4 (TT sf 3) p q := by
    intro p q; rw [keepF e8 (κ := TT sf 3) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e7 (κ := TT sf 3) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e6 (κ := TT sf 3) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e5 (κ := TT sf 3) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]
  obtain ⟨u9, r9', v9, e9, a9, c9⟩ := rect_step (n := n) (inp := inp) M hM hω hω3 w sf hw (TT sf 7) (TT sf 3)
    (TT sf 6) (eM w) (eR1 w) (eCNT w) u0 u8 a8 oM oR1 oCNT (by simp) (by simp)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, TT, SR]; omega)
    (e8.fresh (e7.fresh (e6.fresh (e5.fresh (e4.fresh (e3.fresh (e2.fresh (e1.fresh hfr))))))))
  simp only [vM, vR1, vCNT] at v9 c9

  obtain ⟨u10, r10', v10, e10, a10, c10⟩ := mselC_step (n := n) (inp := inp) w hw (TT sf 8) (TT sf 0) (KCOMP w)
    (eM w) (eCNT w) (eLB w) u0 u9 a9 oM oCNT oLB (by simp) (by simp [Kw])
  simp only [vM, vCNT, vLB] at v10
  have hT0' : ∀ p q, mat u9 (TT sf 0) p q = mat u1 (TT sf 0) p q := by
    intro p q
    rw [keepF e9 (κ := TT sf 0) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e8 (κ := TT sf 0) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e7 (κ := TT sf 0) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega),
      keepF e6 (κ := TT sf 0) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e5 (κ := TT sf 0) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e4 (κ := TT sf 0) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega),
      keepF e3 (κ := TT sf 0) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e2 (κ := TT sf 0) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]
  have hT8 : ∀ p < m, ∀ q < c', mat u10 (TT sf 8) p q =
      mat u0 (FIN sf) ((L + 1) * B + (m + p)) (arr u0 (KCOMP w) ((L + 1) * B + q)) := by
    intro p hp q hq; rw [v10, if_pos ⟨hp, hq⟩, a9 (KCOMP w) (by simp) (by simp), add_comm q, hT0']
    exact hT0 p hp _ (hcomp q hq)

  obtain ⟨u11, r11', v11, e11, a11, c11⟩ := mzip_step (n := n) (inp := inp) .sub w hw (TT sf 9) (TT sf 8)
    (TT sf 7) (eM w) (eCNT w) u0 u10 a10 oM oCNT (by simp)
  simp only [vM, vCNT] at v11 c11

  obtain ⟨u12, r12', v12, e12, a12, c12⟩ := mcopy_step (n := n) (inp := inp) w hw (FIN sf) (TT sf 9) (eM w)
    (eCNT w) (eL0B w) (.lit 0) (.lit 0) (.lit 0) u0 u11 a11 oM oCNT oL0B trivial trivial trivial (by simp only [TT, FIN]; omega)
  simp only [vM, vCNT, vL0B, AE.ev_lit] at v12
  have hFXt : ∀ i j, mat u12 (FX sf) i j = mat u5 (FX sf) i j := by
    intro i j
    rw [keepF e12 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e11 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e10 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e9 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega),
      keepF e8 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e7 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e6 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]
  refine ⟨u12, Runs.seq r1' (Runs.seq r2' (Runs.seq r3' (Runs.seq r4' (Runs.seq r5' (Runs.seq r6'
    (Runs.seq r7' (Runs.seq r8' (Runs.seq r9' (Runs.seq r10' (Runs.seq r11' r12')))))))))), ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq; rw [hFXt]; exact hFX5 p hp q hq
  · intro p hp q hq
    rw [v12, if_pos ⟨by omega, by omega, by omega, by omega⟩]
    simp only [Nat.add_sub_cancel_left, Nat.add_zero, Nat.sub_zero]
    rw [v11, if_pos ⟨hp, hq⟩]
    simp only [ZOp.eval]
    rw [keepF e10 (κ := TT sf 7) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), v9, if_pos ⟨hp, hq⟩, hT8 p hp q hq]
    congr 1
    refine sum_congr rfl (fun a ha => ?_)
    have ha' := mem_range.mp ha
    rw [hFXt, hFX5 p hp a ha', hT3', ← hT3 p hp a ha', hT6 a ha' q hq]
  · let KFt : ℕ → Prop := fun κ => sf + 10 ≤ κ ∨ κ = KBUF ∨ κ = KOBUF ∨ κ = FX sf ∨ κ = FIN sf
    let KIt : ℕ → Prop := fun κ => w + 40 ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT
    have ct : ∀ {u v : MachineState F} {k : ℕ}, Eff (· = TT sf k) (Kw (WS w)) u v → Eff KFt KIt u v :=
      fun h => h.mono (fun κ hκ => Or.inl (by rw [hκ]; simp only [TT]; omega))
        (fun κ hκ => Or.inl (by simp only [Kw, WS] at hκ; omega))
    have cr : ∀ {u v : MachineState F} {k : ℕ}, Eff (fun κ => κ = TT sf k ∨ SR sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF)
        (fun κ => WR w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) u v → Eff KFt KIt u v :=
      fun h => h.mono (fun κ hκ => by
          rcases hκ with h1 | h1 | h1 | h1
          · exact Or.inl (by rw [h1]; simp only [TT]; omega)
          · exact Or.inl (by simp only [SR] at h1; omega)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h1)))
        (fun κ hκ => by
          rcases hκ with h1 | h1 | h1 | h1
          · exact Or.inl (by simp only [WR] at h1; omega)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr h1)))
    have cp : ∀ {u v : MachineState F} {κ0 : ℕ}, (κ0 = FX sf ∨ κ0 = FIN sf) →
        Eff (· = κ0) (Kw (WS w)) u v → Eff KFt KIt u v :=
      fun h0 h => h.mono (fun κ hκ => by
          rw [hκ]; rcases h0 with h0 | h0
          · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h0))))
        (fun κ hκ => Or.inl (by simp only [Kw, WS] at hκ; omega))
    have tr : ∀ {u v x : MachineState F}, Eff KFt KIt u v → Eff KFt KIt v x → Eff KFt KIt u x :=
      fun h1 h2 => (h1.trans h2).mono (fun _ h => h.elim id id) (fun _ h => h.elim id id)
    exact tr (ct e1) (tr (ct e2) (tr (ct e3) (tr (cr e4) (tr (cp (Or.inl rfl) e5) (tr (ct e6) (tr (ct e7)
      (tr (ct e8) (tr (cr e9) (tr (ct e10) (tr (ct e11) (cp (Or.inr rfl) e12)))))))))))
  · have w5 : WIn (AF sf B (L + 1) σ) (AI w B (L + 1) σ) u4 u5 :=
      win_region e5 (fun p q => (L + 1) * B ≤ p ∧ p < (L + 1) * B + m)
        (fun p q hpq => by rw [v5, if_neg (fun h => hpq ⟨h.1, h.2.1⟩)])
        (fun p q hpq => by
          unfold AF; right; right; right; right; left
          refine ⟨rfl, ?_⟩
          have := div_ofs hBpos (L + 1) (p - (L + 1) * B) (by omega)
          rw [Nat.add_sub_cancel' hpq.1] at this; omega)
    have w12 : WIn (AF sf B (L + 1) σ) (AI w B (L + 1) σ) u11 u12 :=
      win_region e12 (fun p q => L * B ≤ p ∧ p < L * B + m)
        (fun p q hpq => by rw [v12, if_neg (fun h => hpq ⟨h.1, h.2.1⟩)])
        (fun p q hpq => by
          unfold AF; right; right; right; left
          refine ⟨rfl, ?_⟩
          have := div_ofs hBpos L (p - L * B) (by omega)
          rw [Nat.add_sub_cancel' hpq.1] at this; omega)
    have tz : ∀ k, sf + 10 ≤ TT sf k := fun k => by simp only [TT]; omega
    exact (win_temp (tz 0) e1).trans ((win_temp (tz 1) e2).trans ((win_temp (tz 2) e3).trans
      ((win_rect (tz 3) e4).trans (w5.trans ((win_temp (tz 4) e6).trans ((win_temp (tz 5) e7).trans
      ((win_temp (tz 6) e8).trans ((win_rect (tz 7) e9).trans ((win_temp (tz 8) e10).trans
      ((win_temp (tz 9) e11).trans w12))))))))))
  · rw [c12, c11, c10]
    rw [c8, c7, c6, c5] at c9
    rw [c3, c2, c1] at c4
    push_cast
    linarith

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem ph1_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf H C0 B : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hBdef : B = 2 ^ H + C0 + 1)
    (L : ℕ) (s : MachineState F) (hctx : Ctx w H B s) (hlv : arr s (KLV w) 0 = L + 1) (hle : L + 1 ≤ H)
    (hcle : arr s (KC w) (L + 1) ≤ C0) (hside : arr s (KSIDE w) (L + 1) ≤ 1) (hfr : Fresh s)
    (hval : RMValid (InM sf B s (L + 1)) (2 ^ L) (arr s (KC w) (L + 1)) (Res w sf B s (2 * L))) :
    ∃ t, Runs n inp (ph1 M nₘ w sf) s t ∧ Pre w H C0 B L t ∧ arr t (KSIDE w) L = 1 ∧
      arr t (KPH w) (L + 1) = 2 ∧
      arr t (KC w) L + (Res w sf B s (2 * L)).r = arr s (KC w) (L + 1) ∧
      (∀ a < arr t (KC w) L, arr t (KCOMP w) ((L + 1) * B + a) < arr s (KC w) (L + 1)) ∧
      (∀ a < arr t (KC w) L, ∀ b < (Res w sf B s (2 * L)).r,
        arr t (KCOMP w) ((L + 1) * B + a) ≠ (Res w sf B s (2 * L)).cols b) ∧
      (∀ a < arr t (KC w) L, ∀ b < arr t (KC w) L,
        arr t (KCOMP w) ((L + 1) * B + a) = arr t (KCOMP w) ((L + 1) * B + b) → a = b) ∧
      (∀ i < 2 ^ L, ∀ j < (Res w sf B s (2 * L)).r, mat t (FX sf) ((L + 1) * B + i) j =
        ∑ k ∈ range (Res w sf B s (2 * L)).r, InM sf B s (L + 1) (2 ^ L + i) ((Res w sf B s (2 * L)).cols k) *
          (Res w sf B s (2 * L)).inv k j) ∧
      (∀ i < 2 ^ L, ∀ j < arr t (KC w) L, InM sf B t L i j =
        InM sf B s (L + 1) (2 ^ L + i) (arr t (KCOMP w) ((L + 1) * B + j)) -
        ∑ a ∈ range (Res w sf B s (2 * L)).r, mat t (FX sf) ((L + 1) * B + i) a *
          InM sf B s (L + 1) ((Res w sf B s (2 * L)).rows a) (arr t (KCOMP w) ((L + 1) * B + j))) ∧
      (∀ q, Res w sf B t q = Res w sf B s q) ∧
      WIn (AF sf B (L + 1) (arr s (KSIDE w) (L + 1))) (AI w B (L + 1) (arr s (KSIDE w) (L + 1))) s t ∧
      (t.cost : ℝ) ≤ s.cost + (2 * max (rmK Cₘ nₘ) 0 + 1) * ((2 ^ L : ℕ) : ℝ) ^ (ω - 1) *
        ((max (2 ^ H) C0 : ℕ) : ℝ) := by
  obtain ⟨hH, hB, hpow⟩ := hctx
  set C := arr s (KC w) (L + 1) with hCdef
  set σ := arr s (KSIDE w) (L + 1) with hσdef
  set r1 := (Res w sf B s (2 * L)).r with hr1def
  have hBpos : 0 < B := by rw [hBdef]; exact Nat.succ_pos _
  have hmB : 2 ^ L < B := two_pow_lt (L := L) hBdef (by omega)
  have hCB : C < B := by rw [hBdef]; have := Nat.zero_le (2 ^ H); omega
  have hr1C : r1 ≤ C := hval.r_le_c
  have hr1m : r1 ≤ 2 ^ L := hval.r_le_m
  have hcl : ∀ a < r1, arr s (KCOLS w) (2 * L * B + a) < C := fun a ha => hval.cols_lt a ha
  have hrl : ∀ a < r1, arr s (KROWS w) (2 * L * B + a) < 2 ^ L := fun a ha => hval.rows_lt a ha
  have hci : ∀ a < r1, ∀ b < r1, arr s (KCOLS w) (2 * L * B + a) = arr s (KCOLS w) (2 * L * B + b) → a = b :=
    fun a ha b hb h => hval.cols_inj a ha b hb h

  obtain ⟨t1, ri, ei, ci, hcnt, hcl1, hne1, hinj1, hreg1⟩ :=
    ph1idx_spec (n := n) (inp := inp) w hw s L B C r1 hlv hB rfl rfl hcl hci
  have f1 : ∀ κ, κ ≠ KMARK w → κ ≠ KJ w → κ ≠ KCNT w → κ ≠ KCOMP w → ∀ i, arr t1 κ i = arr s κ i :=
    fun κ h1 h2 h3 h4 i => ei.frI κ (by rintro (h | h | h | h) <;> contradiction) i
  have m1 : ∀ κ i j, mat t1 κ i j = mat s κ i j := fun κ i j => ei.frF κ id i j
  set c' := arr t1 (KCNT w) 0 with hc'def

  obtain ⟨t2, rf, hFX, hFIN, ef, wf, cf⟩ := ph1fld_spec (n := n) (inp := inp) M hM hω hω3 w sf hw hsf t1
    L B (2 ^ L) C r1 c' σ
    (by rw [f1 _ (by simp) (by simp) (by simp) (by simp), hlv])
    (by rw [f1 _ (by simp) (by simp) (by simp) (by simp), hB])
    (by rw [f1 _ (by simp) (by simp) (by simp) (by simp), hpow L (by omega)])
    (by rw [f1 _ (by simp) (by simp) (by simp) (by simp)])
    (by rw [f1 _ (by simp) (by simp) (by simp) (by simp)]; rfl) rfl hmB hBpos
    (fun b hb => by rw [f1 _ (by simp) (by simp) (by simp) (by simp)]; exact hcl b hb)
    (fun a ha => by rw [f1 _ (by simp) (by simp) (by simp) (by simp)]; exact hrl a ha)
    hcl1 (ei.fresh hfr)
  have f2 : ∀ κ, w ≤ κ → κ < w + 40 → ∀ i, arr t2 κ i = arr t1 κ i :=
    fun κ h1 h2 i => ef.frI κ (by simp only [KCTR, KDIM, KOCT]; omega) i
  have hlv2 : arr t2 (KLV w) 0 = L + 1 := by
    rw [f2 _ (by simp) (by simp), f1 _ (by simp) (by simp) (by simp) (by simp), hlv]
  have hcnt2 : arr t2 (KCNT w) 0 = c' := by rw [f2 _ (by simp) (by simp)]
  have eL_v : (eL w).ev t2.indices 0 = L := by
    simp only [eL, eLV, AE.ev_sub, AE.ev_rd, AE.ev_lit]; rw [hlv2, Nat.add_sub_cancel]
  have eLV_v : (eLV w).ev t2.indices 0 = L + 1 := by simp only [eLV, AE.ev_rd, AE.ev_lit]; rw [hlv2]
  have eCNT_v : (eCNT w).ev t2.indices 0 = c' := by simp only [eCNT, AE.ev_rd, AE.ev_lit]; rw [hcnt2]
  set u1 := setArr t2 (KC w) L c'
  set u2 := setArr u1 (KPH w) (L + 1) 2
  set u3 := setArr u2 (KSIDE w) L 1
  set u4 := setArr u3 (KPH w) L 0
  set t := setArr u4 (KLV w) 0 L
  have agw : ∀ (v : MachineState F) (κ i x : ℕ), κ ≠ KLV w → κ ≠ KCNT w →
      (∀ κ', (κ' = KLV w ∨ κ' = KCNT w) → ∀ i', arr v κ' i' = arr t2 κ' i') →
      ∀ κ', (κ' = KLV w ∨ κ' = KCNT w) → ∀ i', arr (setArr v κ i x) κ' i' = arr t2 κ' i' := by
    intro v κ i x h1 h2 hv κ' hκ' i'
    simp only [arr_setArr]
    rw [if_neg (by rintro ⟨rfl, -⟩; rcases hκ' with h | h; exact h1 h; exact h2 h)]
    exact hv κ' hκ' i'
  have ag0 : ∀ κ', (κ' = KLV w ∨ κ' = KCNT w) → ∀ i', arr t2 κ' i' = arr t2 κ' i' := fun _ _ _ => rfl
  have ag1 := agw t2 (KC w) L c' (by simp) (by simp) ag0
  have ag2 := agw u1 (KPH w) (L + 1) 2 (by simp) (by simp) ag1
  have ag3 := agw u2 (KSIDE w) L 1 (by simp) (by simp) ag2
  have ag4 := agw u3 (KPH w) L 0 (by simp) (by simp) ag3
  have oL : (eL w).okc (fun κ' => κ' = KLV w ∨ κ' = KCNT w) := ⟨⟨Or.inl rfl, trivial⟩, trivial⟩
  have oLV : (eLV w).okc (fun κ' => κ' = KLV w ∨ κ' = KCNT w) := ⟨Or.inl rfl, trivial⟩
  have oCNT : (eCNT w).okc (fun κ' => κ' = KLV w ∨ κ' = KCNT w) := ⟨Or.inr rfl, trivial⟩
  have q1 : Runs n inp (sI w (KC w) (eL w) (eCNT w)) t2 u1 := by
    have := runs_sI (n := n) (inp := inp) w (KC w) (eL w) (eCNT w) t2 t2 ag0 oL oCNT
    rwa [eL_v, eCNT_v] at this
  have q2 : Runs n inp (sI w (KPH w) (eLV w) (.lit 2)) u1 u2 := by
    have := runs_sI (n := n) (inp := inp) w (KPH w) (eLV w) (.lit 2) t2 u1 ag1 oLV trivial
    rwa [eLV_v] at this
  have q3 : Runs n inp (sI w (KSIDE w) (eL w) (.lit 1)) u2 u3 := by
    have := runs_sI (n := n) (inp := inp) w (KSIDE w) (eL w) (.lit 1) t2 u2 ag2 oL trivial
    rwa [eL_v] at this
  have q4 : Runs n inp (sI w (KPH w) (eL w) (.lit 0)) u3 u4 := by
    have := runs_sI (n := n) (inp := inp) w (KPH w) (eL w) (.lit 0) t2 u3 ag3 oL trivial
    rwa [eL_v] at this
  have q5 : Runs n inp (sI w (KLV w) (.lit 0) (eL w)) u4 t := by
    have := runs_sI (n := n) (inp := inp) w (KLV w) (.lit 0) (eL w) t2 u4 ag4 trivial oL
    rwa [eL_v] at this
  have hrun : Runs n inp (ph1 M nₘ w sf) s t :=
    Runs.seq ri (Runs.seq rf (Runs.seq q1 (Runs.seq q2 (Runs.seq q3 (Runs.seq q4 q5)))))

  have hmt : ∀ κ i j, mat t κ i j = mat t2 κ i j := fun _ _ _ => rfl
  have ht_i : ∀ κ i, κ ≠ KC w → κ ≠ KPH w → κ ≠ KSIDE w → κ ≠ KLV w → arr t κ i = arr t2 κ i := by
    intro κ i h1 h2 h3 h4
    simp only [t, u4, u3, u2, u1, arr_setArr]
    rw [if_neg (fun h => h4 h.1), if_neg (fun h => h2 h.1), if_neg (fun h => h3 h.1), if_neg (fun h => h2 h.1),
      if_neg (fun h => h1 h.1)]
  have hcomp_t : ∀ i, arr t (KCOMP w) i = arr t1 (KCOMP w) i := by
    intro i; rw [ht_i _ _ (by simp) (by simp) (by simp) (by simp), f2 _ (by simp) (by simp)]
  have hCt : arr t (KC w) L = c' := by simp [t, u4, u3, u2, u1]
  have hm2s : ∀ κ i j, κ < sf + 10 → κ ≠ KBUF → κ ≠ KOBUF → κ ≠ FX sf → κ ≠ FIN sf →
      mat t2 κ i j = mat s κ i j := by
    intro κ i j h1 h2 h3 h4 h5
    rw [ef.frF κ (by rintro (h | h | h | h | h) <;> [omega; exact h2 h; exact h3 h; exact h4 h; exact h5 h]), m1]
  have hfin : ∀ i j, mat t1 (FIN sf) i j = mat s (FIN sf) i j := fun i j => m1 _ _ _

  have wi : WIn (AF sf B (L + 1) σ) (AI w B (L + 1) σ) s t1 := by
    refine ⟨fun κ i j _ => m1 κ i j, fun κ i hn => ?_, ei.out, ei.fresh, ei.ctr⟩
    by_cases hκ : κ = KCOMP w
    · subst hκ
      refine hreg1 i ?_
      by_contra hc; push Not at hc
      apply hn; unfold AI; right; right; right; right; right; right; right; right; right; right
      refine ⟨rfl, ?_⟩
      have := div_ofs hBpos (L + 1) (i - (L + 1) * B) (by omega)
      rw [Nat.add_sub_cancel' hc.1] at this; omega
    · refine ei.frI κ ?_ i
      rintro (h | h | h | h)
      · exact hn (by unfold AI; left; rw [h]; simp)
      · exact hn (by unfold AI; left; rw [h]; simp)
      · exact hn (by unfold AI; left; rw [h]; simp)
      · exact hκ h
  have wfin : WIn (AF sf B (L + 1) σ) (AI w B (L + 1) σ) t2 t :=
    (win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KC]; omega)).trans
      ((win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KPH]; omega)).trans
      ((win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KSIDE]; omega)).trans
      ((win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KPH]; omega)).trans
      (win_setArr _ _ _ _ (by unfold AI; simp) (by simp only [KCTR, KLV]; omega)))))
  have hwin := wi.trans (wf.trans wfin)
  refine ⟨t, hrun, ⟨Ctx.of_win hw ⟨hH, hB, hpow⟩ hwin, by simp [t], by simp [t, u4, u3, u2, u1], by omega,
      by rw [hCt]; omega, by simp [t, u4, u3, u2, u1], hwin.fresh hfr⟩,
    by simp [t, u4, u3, u2, u1], by simp [t, u4, u3, u2, u1], by rw [hCt]; omega, ?_, ?_, ?_, ?_, ?_, ?_,
    hwin, ?_⟩
  · intro a ha; rw [hCt] at ha; rw [hcomp_t]; exact hcl1 a ha
  · intro a ha b hb; rw [hCt] at ha; rw [hcomp_t]; exact hne1 a ha b hb
  · intro a ha b hb h; rw [hCt] at ha hb; rw [hcomp_t, hcomp_t] at h; exact hinj1 a ha b hb h
  · intro i hi j hj
    rw [hmt, hFX i hi j hj]
    refine sum_congr rfl (fun k _ => ?_)
    rw [hfin, m1, f1 _ (by simp) (by simp) (by simp) (by simp)]
    simp only [InM, Res]
  · intro i hi j hj
    rw [hCt] at hj
    simp only [InM]
    rw [hmt, hFIN i hi j hj, hfin, hcomp_t]
    congr 1
    refine sum_congr rfl (fun a _ => ?_)
    rw [hmt, hfin, f1 (KROWS w) (by simp) (by simp) (by simp) (by simp)]
    simp only [Res]
  · intro q
    simp only [Res]
    rw [ht_i _ _ (by simp) (by simp) (by simp) (by simp), f2 _ (by simp) (by simp),
      f1 _ (by simp) (by simp) (by simp) (by simp)]
    congr 1
    · funext a; rw [ht_i _ _ (by simp) (by simp) (by simp) (by simp), f2 _ (by simp) (by simp),
        f1 _ (by simp) (by simp) (by simp) (by simp)]
    · funext a; rw [ht_i _ _ (by simp) (by simp) (by simp) (by simp), f2 _ (by simp) (by simp),
        f1 _ (by simp) (by simp) (by simp) (by simp)]
    · funext a b; rw [hmt, hm2s _ _ _ (by simp only [FINV, FDET]; omega) (by simp only [FINV, FDET, KBUF]; omega)
        (by simp only [FINV, FDET, KOBUF]; omega) (by simp only [FINV, FDET, FX]; omega) (by simp only [FINV, FDET, FIN]; omega)]
    · rw [hmt, hm2s _ _ _ (by simp only [FINV, FDET]; omega) (by simp only [FINV, FDET, KBUF]; omega)
        (by simp only [FINV, FDET, KOBUF]; omega) (by simp only [FINV, FDET, FX]; omega) (by simp only [FINV, FDET, FIN]; omega)]
  ·
    have hW1 : 2 ^ L ≤ max (2 ^ H) C0 := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (le_max_left _ _)
    have hW2 : C ≤ max (2 ^ H) C0 := le_trans hcle (le_max_right _ _)
    have hc'C : c' ≤ C := by omega
    have b1 := fb_le hω (le_refl (2 ^ L)) hr1m (hr1C.trans hW2) hW1
    have b2 := fb_le hω (le_refl (2 ^ L)) hr1m (hc'C.trans hW2) hW1
    have b3 := lin_le hω (le_refl (2 ^ L)) (hc'C.trans hW2)
    have hK : rmK Cₘ nₘ ≤ max (rmK Cₘ nₘ) 0 := le_max_left _ _
    have hK0 : (0 : ℝ) ≤ max (rmK Cₘ nₘ) 0 := le_max_right _ _
    have f1n := fb_nonneg ω (2 ^ L) r1 r1
    have f2n := fb_nonneg ω (2 ^ L) r1 c'
    have e1 : rmK Cₘ nₘ * fb ω (2 ^ L) r1 r1 ≤ max (rmK Cₘ nₘ) 0 * (((2 ^ L : ℕ) : ℝ) ^ (ω - 1) * ((max (2 ^ H) C0 : ℕ) : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right hK f1n) (mul_le_mul_of_nonneg_left b1 hK0)
    have e2 : rmK Cₘ nₘ * fb ω (2 ^ L) r1 c' ≤ max (rmK Cₘ nₘ) 0 * (((2 ^ L : ℕ) : ℝ) ^ (ω - 1) * ((max (2 ^ H) C0 : ℕ) : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right hK f2n) (mul_le_mul_of_nonneg_left b2 hK0)
    have hct : (t.cost : ℝ) = t2.cost := by simp [t, u4, u3, u2, u1]
    rw [hct, ci] at *
    rw [ci] at cf
    nlinarith [cf, e1, e2, b3]

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem ph2fld_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (u0 : MachineState F) (L B m C r1 r2 σ : ℕ)
    (hlv : arr u0 (KLV w) 0 = L + 1) (hB : arr u0 (KBIG w) 0 = B) (hpow : arr u0 (KPOW w) L = m)
    (hC : arr u0 (KC w) (L + 1) = C) (hr1 : arr u0 (KR w) (2 * L) = r1) (hr2 : arr u0 (KR w) (2 * L + 1) = r2)
    (hσ : arr u0 (KSIDE w) (L + 1) = σ) (hσ1 : σ ≤ 1)
    (hmB : m < B) (hBpos : 0 < B) (hrB : r1 + r2 < B)
    (hrowsL : ∀ a < r1, arr u0 (KROWS w) (2 * L * B + a) < m)
    (hrowsR : ∀ a < r2, arr u0 (KROWS w) ((2 * L + 1) * B + a) < m)
    (hcc : ∀ j < r2, arr u0 (KCC w) j < C) (hfr : Fresh u0) :
    ∃ t, Runs n inp (ph2fld M nₘ w sf) u0 t ∧
      ∃ W W2 W3 V : ℕ → ℕ → F,
      (∀ i < r1, ∀ j < r2, W i j = ∑ k ∈ range r1, mat u0 (FINV sf) (2 * L * B + i) k *
        mat u0 (FIN sf) ((L + 1) * B + arr u0 (KROWS w) (2 * L * B + k)) (arr u0 (KCC w) j)) ∧
      (∀ i < r1, ∀ j < r2, W2 i j = ∑ k ∈ range r2, W i k * mat u0 (FINV sf) ((2 * L + 1) * B + k) j) ∧
      (∀ i < r1, ∀ j < r1, W3 i j = ∑ k ∈ range r2, W2 i k *
        mat u0 (FX sf) ((L + 1) * B + arr u0 (KROWS w) ((2 * L + 1) * B + k)) j) ∧
      (∀ i < r2, ∀ j < r1, V i j = ∑ k ∈ range r2, mat u0 (FINV sf) ((2 * L + 1) * B + i) k *
        mat u0 (FX sf) ((L + 1) * B + arr u0 (KROWS w) ((2 * L + 1) * B + k)) j) ∧
      (∀ a < r1 + r2, ∀ b < r1 + r2, mat t (FINV sf) ((2 * (L + 1) + σ) * B + a) b =
        if a < r1 then (if b < r1 then mat u0 (FINV sf) (2 * L * B + a) b + W3 a b else - W2 a (b - r1))
        else (if b < r1 then - V (a - r1) b else mat u0 (FINV sf) ((2 * L + 1) * B + (a - r1)) (b - r1))) ∧
      mat t (FDET sf) (2 * (L + 1) + σ) 0 = mat u0 (FDET sf) (2 * L) 0 * mat u0 (FDET sf) (2 * L + 1) 0 ∧
      Eff (fun κ => sf + 10 ≤ κ ∨ κ = KBUF ∨ κ = KOBUF ∨ κ = FINV sf ∨ κ = FDET sf)
        (fun κ => w + 40 ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) u0 t ∧
      WIn (AF sf B (L + 1) σ) (AI w B (L + 1) σ) u0 t ∧
      (t.cost : ℝ) ≤ u0.cost + rmK Cₘ nₘ * fb ω r1 r1 r2 + rmK Cₘ nₘ * fb ω r1 r2 r2 +
        rmK Cₘ nₘ * fb ω r1 r2 r1 + rmK Cₘ nₘ * fb ω r2 r2 r1 + ((r1 * r1 + r1 * r2 + r2 * r1 + 1 : ℕ) : ℝ) := by
  have vM : (eM w).ev u0.indices 0 = m := by
    simp only [eM, eL, eLV, AE.ev_rd, AE.ev_lit, AE.ev_sub]; rw [hlv, Nat.add_sub_cancel, hpow]
  have vCL : (eCL w).ev u0.indices 0 = C := by
    simp only [eCL, eLV, AE.ev_rd, AE.ev_lit]; rw [hlv, hC]
  have vLB : (eLB w).ev u0.indices 0 = (L + 1) * B := by
    simp only [eLB, eLV, eB, AE.ev_rd, AE.ev_lit, AE.ev_mul]; rw [hlv, hB]
  have vQlB : (eQlB w).ev u0.indices 0 = 2 * L * B := by
    simp only [eQlB, eQl, eL, eLV, eB, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub]; rw [hlv, hB, Nat.add_sub_cancel]
  have vQrB : (eQrB w).ev u0.indices 0 = (2 * L + 1) * B := by
    simp only [eQrB, eQr, eL, eLV, eB, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub, AE.ev_add]
    rw [hlv, hB, Nat.add_sub_cancel]
  have vQ : (eQ w).ev u0.indices 0 = 2 * (L + 1) + σ := by
    simp only [eQ, eLV, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_add]; rw [hlv, hσ]
  have vQl : (eQl w).ev u0.indices 0 = 2 * L := by
    simp only [eQl, eL, eLV, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub]; rw [hlv, Nat.add_sub_cancel]
  have vQr : (eQr w).ev u0.indices 0 = 2 * L + 1 := by
    simp only [eQr, eL, eLV, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub, AE.ev_add]; rw [hlv, Nat.add_sub_cancel]
  have vQB : (eQB w).ev u0.indices 0 = (2 * (L + 1) + σ) * B := by
    simp only [eQB, AE.ev_mul]; rw [vQ]; simp only [eB, AE.ev_rd, AE.ev_lit]; rw [hB]
  have vR1 : (eR1 w).ev u0.indices 0 = r1 := by
    simp only [eR1, AE.ev_rd]; rw [vQl, hr1]
  have vR2 : (eR2 w).ev u0.indices 0 = r2 := by
    simp only [eR2, AE.ev_rd]; rw [vQr, hr2]
  have vQBR : (AE.add (eQB w) (eR1 w)).ev u0.indices 0 = (2 * (L + 1) + σ) * B + r1 := by
    simp only [AE.ev_add]; rw [vQB, vR1]
  have oM : (eM w).okc (PK w) := by simp [AE.okc, eM, eL, eLV, PK]
  have oCL : (eCL w).okc (PK w) := by simp [AE.okc, eCL, eLV, PK]
  have oLB : (eLB w).okc (PK w) := by simp [AE.okc, eLB, eLV, eB, PK]
  have oQlB : (eQlB w).okc (PK w) := by simp [AE.okc, eQlB, eQl, eL, eLV, eB, PK]
  have oQrB : (eQrB w).okc (PK w) := by simp [AE.okc, eQrB, eQr, eL, eLV, eB, PK]
  have oQB : (eQB w).okc (PK w) := by simp [AE.okc, eQB, eQ, eLV, eB, PK]
  have oQ : (eQ w).okc (PK w) := by simp [AE.okc, eQ, eLV, PK]
  have oQl : (eQl w).okc (PK w) := by simp [AE.okc, eQl, eL, eLV, PK]
  have oQr : (eQr w).okc (PK w) := by simp [AE.okc, eQr, eL, eLV, PK]
  have oR1 : (eR1 w).okc (PK w) := by simp [AE.okc, eR1, eQl, eL, eLV, PK]
  have oR2 : (eR2 w).okc (PK w) := by simp [AE.okc, eR2, eQr, eL, eLV, PK]
  have oQBR : (AE.add (eQB w) (eR1 w)).okc (PK w) := ⟨oQB, oR1⟩

  obtain ⟨u1, r1', v1, e1, a1, c1⟩ := mcopy_step (n := n) (inp := inp) w hw (TT sf 4) (FIN sf) (eM w) (eCL w)
    (.lit 0) (.lit 0) (eLB w) (.lit 0) u0 u0 (IAg.refl w u0) oM oCL trivial trivial oLB trivial (by simp only [TT, FIN, FX, FINV, FDET]; omega)
  simp only [vM, vCL, vLB, AE.ev_lit] at v1
  have hT4 : ∀ p < m, ∀ q < C, mat u1 (TT sf 4) p q = mat u0 (FIN sf) ((L + 1) * B + p) q := by
    intro p hp q hq; rw [v1, if_pos ⟨by omega, by omega, by omega, by omega⟩]
    congr 1 <;> omega

  obtain ⟨u2, r2', v2, e2, a2, c2⟩ := mselR_step (n := n) (inp := inp) w hw (TT sf 5) (TT sf 4) (KROWS w)
    (eR1 w) (eCL w) (eQlB w) u0 u1 a1 oR1 oCL oQlB (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp [Kw])
  simp only [vR1, vCL, vQlB] at v2
  have hT5 : ∀ p < r1, ∀ q < C, mat u2 (TT sf 5) p q =
      mat u0 (FIN sf) ((L + 1) * B + arr u0 (KROWS w) (2 * L * B + p)) q := by
    intro p hp q hq; rw [v2, if_pos ⟨hp, hq⟩, a1 (KROWS w) (by simp) (by simp), add_comm p]
    exact hT4 _ (hrowsL p hp) q hq

  obtain ⟨u3, r3', v3, e3, a3, c3⟩ := mselC_step (n := n) (inp := inp) w hw (TT sf 6) (TT sf 5) (KCC w)
    (eR1 w) (eR2 w) (.lit 0) u0 u2 a2 oR1 oR2 trivial (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp [Kw])
  simp only [vR1, vR2, AE.ev_lit, Nat.add_zero] at v3
  have hT6 : ∀ p < r1, ∀ q < r2, mat u3 (TT sf 6) p q =
      mat u0 (FIN sf) ((L + 1) * B + arr u0 (KROWS w) (2 * L * B + p)) (arr u0 (KCC w) q) := by
    intro p hp q hq; rw [v3, if_pos ⟨hp, hq⟩, a2 (KCC w) (by simp) (by simp)]
    exact hT5 p hp _ (hcc q hq)

  obtain ⟨u4, r4', v4, e4, a4, c4⟩ := mcopy_step (n := n) (inp := inp) w hw (TT sf 2) (FINV sf) (eR1 w) (eR1 w)
    (.lit 0) (.lit 0) (eQlB w) (.lit 0) u0 u3 a3 oR1 oR1 trivial trivial oQlB trivial (by simp only [TT, FIN, FX, FINV, FDET]; omega)
  simp only [vR1, vQlB, AE.ev_lit] at v4
  have hT2 : ∀ p < r1, ∀ q < r1, mat u4 (TT sf 2) p q = mat u0 (FINV sf) (2 * L * B + p) q := by
    intro p hp q hq; rw [v4, if_pos ⟨by omega, by omega, by omega, by omega⟩, keepF e3 (κ := FINV sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e2 (κ := FINV sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e1 (κ := FINV sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]
    congr 1 <;> omega

  obtain ⟨u5, r5', v5, e5, a5, c5⟩ := rect_step (n := n) (inp := inp) M hM hω hω3 w sf hw (TT sf 10) (TT sf 2)
    (TT sf 6) (eR1 w) (eR1 w) (eR2 w) u0 u4 a4 oR1 oR1 oR2 (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, TT, SR]; omega) (e4.fresh (e3.fresh (e2.fresh (e1.fresh hfr))))
  simp only [vR1, vR2] at v5 c5

  obtain ⟨u6, r6', v6, e6, a6, c6⟩ := mcopy_step (n := n) (inp := inp) w hw (TT sf 11) (FINV sf) (eR2 w) (eR2 w)
    (.lit 0) (.lit 0) (eQrB w) (.lit 0) u0 u5 a5 oR2 oR2 trivial trivial oQrB trivial (by simp only [TT, FIN, FX, FINV, FDET]; omega)
  simp only [vR2, vQrB, AE.ev_lit] at v6
  have hT11 : ∀ p < r2, ∀ q < r2, mat u6 (TT sf 11) p q = mat u0 (FINV sf) ((2 * L + 1) * B + p) q := by
    intro p hp q hq; rw [v6, if_pos ⟨by omega, by omega, by omega, by omega⟩, keepF e5 (κ := FINV sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e4 (κ := FINV sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e3 (κ := FINV sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e2 (κ := FINV sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e1 (κ := FINV sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]
    congr 1 <;> omega

  obtain ⟨u7, r7', v7, e7, a7, c7⟩ := rect_step (n := n) (inp := inp) M hM hω hω3 w sf hw (TT sf 12) (TT sf 10)
    (TT sf 11) (eR1 w) (eR2 w) (eR2 w) u0 u6 a6 oR1 oR2 oR2 (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, TT, SR]; omega) (e6.fresh (e5.fresh (e4.fresh (e3.fresh (e2.fresh (e1.fresh hfr))))))
  simp only [vR1, vR2] at v7 c7

  obtain ⟨u8, r8', v8, e8, a8, c8⟩ := mcopy_step (n := n) (inp := inp) w hw (TT sf 3) (FX sf) (eM w) (eR1 w)
    (.lit 0) (.lit 0) (eLB w) (.lit 0) u0 u7 a7 oM oR1 trivial trivial oLB trivial (by simp only [TT, FIN, FX, FINV, FDET]; omega)
  simp only [vM, vR1, vLB, AE.ev_lit] at v8
  have hT3 : ∀ p < m, ∀ q < r1, mat u8 (TT sf 3) p q = mat u0 (FX sf) ((L + 1) * B + p) q := by
    intro p hp q hq; rw [v8, if_pos ⟨by omega, by omega, by omega, by omega⟩, keepF e7 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e6 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e5 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e4 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e3 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e2 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e1 (κ := FX sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]
    congr 1 <;> omega

  obtain ⟨u9, r9', v9, e9, a9, c9⟩ := mselR_step (n := n) (inp := inp) w hw (TT sf 13) (TT sf 3) (KROWS w)
    (eR2 w) (eR1 w) (eQrB w) u0 u8 a8 oR2 oR1 oQrB (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp [Kw])
  simp only [vR2, vR1, vQrB] at v9
  have hT13 : ∀ p < r2, ∀ q < r1, mat u9 (TT sf 13) p q =
      mat u0 (FX sf) ((L + 1) * B + arr u0 (KROWS w) ((2 * L + 1) * B + p)) q := by
    intro p hp q hq; rw [v9, if_pos ⟨hp, hq⟩, a8 (KROWS w) (by simp) (by simp), add_comm p]
    exact hT3 _ (hrowsR p hp) q hq

  obtain ⟨u10, r10', v10, e10, a10, c10⟩ := rect_step (n := n) (inp := inp) M hM hω hω3 w sf hw (TT sf 14)
    (TT sf 12) (TT sf 13) (eR1 w) (eR2 w) (eR1 w) u0 u9 a9 oR1 oR2 oR1 (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, TT, SR]; omega) (e9.fresh (e8.fresh (e7.fresh (e6.fresh (e5.fresh (e4.fresh (e3.fresh (e2.fresh (e1.fresh hfr)))))))))
  simp only [vR1, vR2] at v10 c10

  obtain ⟨u11, r11', v11, e11, a11, c11⟩ := rect_step (n := n) (inp := inp) M hM hω hω3 w sf hw (TT sf 15)
    (TT sf 11) (TT sf 13) (eR2 w) (eR2 w) (eR1 w) u0 u10 a10 oR2 oR2 oR1 (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp only [TT, FIN, FX, FINV, FDET]; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, TT, SR]; omega) (e10.fresh (e9.fresh (e8.fresh (e7.fresh (e6.fresh (e5.fresh (e4.fresh (e3.fresh (e2.fresh (e1.fresh hfr))))))))))
  simp only [vR1, vR2] at v11 c11

  obtain ⟨u12, r12', v12, e12, a12, c12⟩ := mzip_step (n := n) (inp := inp) .add w hw (TT sf 16) (TT sf 2)
    (TT sf 14) (eR1 w) (eR1 w) u0 u11 a11 oR1 oR1 (by simp only [TT]; omega)
  simp only [vR1] at v12 c12

  obtain ⟨u13, r13', v13, e13, a13, c13⟩ := mfill_step (n := n) (inp := inp) w hw (TT sf 17) (eR1 w) (eR2 w)
    (0 : F) u0 u12 a12 oR1 oR2
  simp only [vR1, vR2] at v13

  obtain ⟨u14, r14', v14, e14, a14, c14⟩ := mzip_step (n := n) (inp := inp) .sub w hw (TT sf 18) (TT sf 17)
    (TT sf 12) (eR1 w) (eR2 w) u0 u13 a13 oR1 oR2 (by simp only [TT]; omega)
  simp only [vR1, vR2] at v14 c14

  obtain ⟨u15, r15', v15, e15, a15, c15⟩ := mfill_step (n := n) (inp := inp) w hw (TT sf 19) (eR2 w) (eR1 w)
    (0 : F) u0 u14 a14 oR2 oR1
  simp only [vR1, vR2] at v15

  obtain ⟨u16, r16', v16, e16, a16, c16⟩ := mzip_step (n := n) (inp := inp) .sub w hw (TT sf 20) (TT sf 19)
    (TT sf 15) (eR2 w) (eR1 w) u0 u15 a15 oR2 oR1 (by simp only [TT]; omega)
  simp only [vR1, vR2] at v16 c16

  obtain ⟨u17, r17', v17, e17, a17, c17⟩ := mcopy_step (n := n) (inp := inp) w hw (FINV sf) (TT sf 16) (eR1 w)
    (eR1 w) (eQB w) (.lit 0) (.lit 0) (.lit 0) u0 u16 a16 oR1 oR1 oQB trivial trivial trivial (by simp only [TT, FIN, FX, FINV, FDET]; omega)
  simp only [vR1, vQB, AE.ev_lit] at v17
  obtain ⟨u18, r18', v18, e18, a18, c18⟩ := mcopy_step (n := n) (inp := inp) w hw (FINV sf) (TT sf 18) (eR1 w)
    (eR2 w) (eQB w) (eR1 w) (.lit 0) (.lit 0) u0 u17 a17 oR1 oR2 oQB oR1 trivial trivial (by simp only [TT, FIN, FX, FINV, FDET]; omega)
  simp only [vR1, vR2, vQB, AE.ev_lit] at v18
  obtain ⟨u19, r19', v19, e19, a19, c19⟩ := mcopy_step (n := n) (inp := inp) w hw (FINV sf) (TT sf 20) (eR2 w)
    (eR1 w) (.add (eQB w) (eR1 w)) (.lit 0) (.lit 0) (.lit 0) u0 u18 a18 oR2 oR1 oQBR trivial trivial trivial (by simp only [TT, FIN, FX, FINV, FDET]; omega)
  simp only [vR1, vR2, vQBR, AE.ev_lit] at v19
  obtain ⟨u20, r20', v20, e20, a20, c20⟩ := mcopy_step (n := n) (inp := inp) w hw (FINV sf) (TT sf 11) (eR2 w)
    (eR2 w) (.add (eQB w) (eR1 w)) (eR1 w) (.lit 0) (.lit 0) u0 u19 a19 oR2 oR2 oQBR oR1 trivial trivial (by simp only [TT, FIN, FX, FINV, FDET]; omega)
  simp only [vR1, vR2, vQBR, AE.ev_lit] at v20

  have q21 := runs_mul (n := n) (inp := inp) (Kl w (FDET sf)) (I w (eQ w)) (Kl w 0) (Kl w (FDET sf)) (I w (eQl w))
    (Kl w 0) (Kl w (FDET sf)) (I w (eQr w)) (Kl w 0) u20
  simp only [eval_Kl] at q21
  rw [ev_I a20 oQ, ev_I a20 oQl, ev_I a20 oQr, vQ, vQl, vQr] at q21
  set QB := (2 * (L + 1) + σ) * B with hQB
  have hdet20 : ∀ i j, mat u20 (FDET sf) i j = mat u0 (FDET sf) i j := by
    intro i j; rw [keepF e20 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e19 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e18 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e17 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e16 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e15 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e14 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e13 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e12 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e11 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e10 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e9 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e8 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e7 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e6 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e5 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e4 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e3 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e2 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e1 (κ := FDET sf) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]
  refine ⟨_, Runs.seq r1' (Runs.seq r2' (Runs.seq r3' (Runs.seq r4' (Runs.seq r5' (Runs.seq r6' (Runs.seq r7'
    (Runs.seq r8' (Runs.seq r9' (Runs.seq r10' (Runs.seq r11' (Runs.seq r12' (Runs.seq r13' (Runs.seq r14'
    (Runs.seq r15' (Runs.seq r16' (Runs.seq r17' (Runs.seq r18' (Runs.seq r19' (Runs.seq r20' q21))))))))))))))))))),
    fun i j => mat u5 (TT sf 10) i j, fun i j => mat u7 (TT sf 12) i j, fun i j => mat u10 (TT sf 14) i j,
    fun i j => mat u11 (TT sf 15) i j, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    simp only
    rw [v5, if_pos ⟨hi, hj⟩]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' := mem_range.mp hk
    rw [hT2 i hi k hk', keepF e4 (κ := TT sf 6) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), hT6 k hk' j hj]
  · intro i hi j hj
    simp only
    rw [v7, if_pos ⟨hi, hj⟩]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' := mem_range.mp hk
    rw [keepF e6 (κ := TT sf 10) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), hT11 k hk' j hj]
  · intro i hi j hj
    simp only
    rw [v10, if_pos ⟨hi, hj⟩]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' := mem_range.mp hk
    rw [keepF e9 (κ := TT sf 12) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e8 (κ := TT sf 12) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), hT13 k hk' j hj]
  · intro i hi j hj
    simp only
    rw [v11, if_pos ⟨hi, hj⟩]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' := mem_range.mp hk
    rw [keepF e10 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e9 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e8 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e7 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), hT11 i hi k hk', keepF e10 (κ := TT sf 13) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), hT13 k hk' j hj]
  · intro a ha b hb
    have h21 : mat (charge (setMat u20 (FDET sf) (2 * (L + 1) + σ) 0
        (mat u20 (FDET sf) (2 * L) 0 * mat u20 (FDET sf) (2 * L + 1) 0)) 1 0) (FINV sf) (QB + a) b =
        mat u20 (FINV sf) (QB + a) b := by
      simp only [mat_charge, mat_setMat]; rw [if_neg (by simp only [FINV, FDET]; omega)]
    rw [h21, v20]
    by_cases ha1 : a < r1
    · rw [if_neg (by omega), v19, if_neg (by omega)]
      by_cases hb1 : b < r1
      · rw [v18, if_neg (by omega), v17, if_pos ⟨by omega, by omega, by omega, by omega⟩, if_pos ha1, if_pos hb1]
        simp only [Nat.add_sub_cancel_left, Nat.add_zero, Nat.sub_zero]
        rw [keepF e16 (κ := TT sf 16) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e15 (κ := TT sf 16) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e14 (κ := TT sf 16) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e13 (κ := TT sf 16) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), v12, if_pos ⟨ha1, hb1⟩]
        simp only [ZOp.eval]
        rw [keepF e11 (κ := TT sf 2) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e10 (κ := TT sf 2) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e9 (κ := TT sf 2) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e8 (κ := TT sf 2) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e7 (κ := TT sf 2) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e6 (κ := TT sf 2) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e5 (κ := TT sf 2) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), hT2 a ha1 b hb1, keepF e11 (κ := TT sf 14) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega)]
      · rw [v18, if_pos ⟨by omega, by omega, by omega, by omega⟩, if_pos ha1, if_neg hb1]
        simp only [Nat.add_sub_cancel_left, Nat.add_zero, Nat.sub_zero]
        rw [keepF e17 (κ := TT sf 18) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e16 (κ := TT sf 18) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e15 (κ := TT sf 18) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), v14, if_pos ⟨ha1, by omega⟩]
        simp only [ZOp.eval]
        rw [v13, if_pos ⟨ha1, by omega⟩, keepF e13 (κ := TT sf 12) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e12 (κ := TT sf 12) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e11 (κ := TT sf 12) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e10 (κ := TT sf 12) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e9 (κ := TT sf 12) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e8 (κ := TT sf 12) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), zero_sub]
    · by_cases hb1 : b < r1
      · rw [if_neg (by omega), v19, if_pos ⟨by omega, by omega, by omega, by omega⟩, if_neg ha1, if_pos hb1]
        simp only [Nat.add_zero, Nat.sub_zero]
        rw [show QB + a - (QB + r1) = a - r1 by omega, keepF e18 (κ := TT sf 20) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e17 (κ := TT sf 20) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), v16, if_pos ⟨by omega, hb1⟩]
        simp only [ZOp.eval]
        rw [v15, if_pos ⟨by omega, hb1⟩, keepF e15 (κ := TT sf 15) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e14 (κ := TT sf 15) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e13 (κ := TT sf 15) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e12 (κ := TT sf 15) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), zero_sub]
      · rw [if_pos ⟨by omega, by omega, by omega, by omega⟩, if_neg ha1, if_neg hb1]
        simp only [Nat.add_zero]
        rw [show QB + a - (QB + r1) = a - r1 by omega, keepF e19 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e18 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e17 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e16 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e15 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e14 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e13 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e12 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e11 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e10 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e9 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e8 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), keepF e7 (κ := TT sf 11) (by simp only [TT, FIN, FX, FINV, FDET, SR, KBUF, KOBUF]; omega), hT11 (a - r1) (by omega) (b - r1) (by omega)]
  · simp only [mat_charge, mat_setMat, hdet20]; simp
  · let KFt : ℕ → Prop := fun κ => sf + 10 ≤ κ ∨ κ = KBUF ∨ κ = KOBUF ∨ κ = FINV sf ∨ κ = FDET sf
    let KIt : ℕ → Prop := fun κ => w + 40 ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT
    have ct : ∀ {u v : MachineState F} {k : ℕ}, Eff (· = TT sf k) (Kw (WS w)) u v → Eff KFt KIt u v :=
      fun h => h.mono (fun κ hκ => Or.inl (by rw [hκ]; simp only [TT]; omega))
        (fun κ hκ => Or.inl (by simp only [Kw, WS] at hκ; omega))
    have cr : ∀ {u v : MachineState F} {k : ℕ}, Eff (fun κ => κ = TT sf k ∨ SR sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF)
        (fun κ => WR w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) u v → Eff KFt KIt u v :=
      fun h => h.mono (fun κ hκ => by
          rcases hκ with h1 | h1 | h1 | h1
          · exact Or.inl (by rw [h1]; simp only [TT]; omega)
          · exact Or.inl (by simp only [SR] at h1; omega)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h1)))
        (fun κ hκ => by
          rcases hκ with h1 | h1 | h1 | h1
          · exact Or.inl (by simp only [WR] at h1; omega)
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr h1)))
    have cp : ∀ {u v : MachineState F}, Eff (· = FINV sf) (Kw (WS w)) u v → Eff KFt KIt u v :=
      fun h => h.mono (fun κ hκ => Or.inr (Or.inr (Or.inr (Or.inl hκ))))
        (fun κ hκ => Or.inl (by simp only [Kw, WS] at hκ; omega))
    have cd : Eff KFt KIt u20 (charge (setMat u20 (FDET sf) (2 * (L + 1) + σ) 0
        (mat u20 (FDET sf) (2 * L) 0 * mat u20 (FDET sf) (2 * L + 1) 0)) 1 0) :=
      ((Eff.setMat _ _ _ _ _).trans (Eff.charge _ 1 0)).mono
        (fun κ hκ => by rcases hκ with h | h; exact Or.inr (Or.inr (Or.inr (Or.inr h))); exact h.elim)
        (fun κ hκ => by rcases hκ with h | h <;> exact h.elim)
    have tr : ∀ {u v x : MachineState F}, Eff KFt KIt u v → Eff KFt KIt v x → Eff KFt KIt u x :=
      fun h1 h2 => (h1.trans h2).mono (fun _ h => h.elim id id) (fun _ h => h.elim id id)
    exact (tr (ct e1) (tr (ct e2) (tr (ct e3) (tr (ct e4) (tr (cr e5) (tr (ct e6) (tr (cr e7) (tr (ct e8) (tr (ct e9) (tr (cr e10) (tr (cr e11) (tr (ct e12) (tr (ct e13) (tr (ct e14) (tr (ct e15) (tr (ct e16) (tr (cp e17) (tr (cp e18) (tr (cp e19) (tr (cp e20) cd))))))))))))))))))))
  · have tz : ∀ k, sf + 10 ≤ TT sf k := fun k => by simp only [TT]; omega
    have wreg : ∀ {u v : MachineState F} {zi zj a b xi xj : ℕ} {κX : ℕ},
        (∀ p q, mat v (FINV sf) p q = if zi ≤ p ∧ p < zi + a ∧ zj ≤ q ∧ q < zj + b
          then mat u κX (p - zi + xi) (q - zj + xj) else mat u (FINV sf) p q) →
        Eff (· = FINV sf) (Kw (WS w)) u v → QB ≤ zi → zi + a ≤ QB + (r1 + r2) →
        WIn (AF sf B (L + 1) σ) (AI w B (L + 1) σ) u v := by
      intro u v zi zj a b xi xj κX hv he h1 h2
      exact win_region he (fun p q => zi ≤ p ∧ p < zi + a)
        (fun p q hpq => by rw [hv, if_neg (fun h => hpq ⟨h.1, h.2.1⟩)])
        (fun p q hpq => by
          unfold AF; right; right; right; right; right; left
          refine ⟨rfl, Or.inr ?_⟩
          have := div_ofs hBpos (2 * (L + 1) + σ) (p - QB) (by omega)
          rw [Nat.add_sub_cancel' (by omega : QB ≤ p)] at this; exact this)
    have w21 : WIn (AF sf B (L + 1) σ) (AI w B (L + 1) σ) u20 (charge (setMat u20 (FDET sf) (2 * (L + 1) + σ) 0
        (mat u20 (FDET sf) (2 * L) 0 * mat u20 (FDET sf) (2 * L + 1) 0)) 1 0) :=
      (win_setMat _ _ _ _ _ (by unfold AF; right; right; right; right; right; right; exact ⟨rfl, Or.inr rfl⟩)).trans
        (win_charge _ _ _)
    have v17' := v17; have v18' := v18; have v19' := v19; have v20' := v20
    exact (win_temp (tz 4) e1).trans ((win_temp (tz 5) e2).trans ((win_temp (tz 6) e3).trans ((win_temp (tz 2) e4).trans ((win_rect (tz 10) e5).trans ((win_temp (tz 11) e6).trans ((win_rect (tz 12) e7).trans ((win_temp (tz 3) e8).trans ((win_temp (tz 13) e9).trans ((win_rect (tz 14) e10).trans ((win_rect (tz 15) e11).trans ((win_temp (tz 16) e12).trans ((win_temp (tz 17) e13).trans ((win_temp (tz 18) e14).trans ((win_temp (tz 19) e15).trans ((win_temp (tz 20) e16).trans ((wreg v17 e17 le_rfl (by omega)).trans ((wreg v18 e18 le_rfl (by omega)).trans ((wreg v19 e19 (by omega) (by omega)).trans ((wreg v20 e20 (by omega) (by omega)).trans (w21))))))))))))))))))))
  · simp only [charge_cost, setMat_cost]
    rw [c20, c19, c18, c17, c16, c15, c14, c13, c12] at *
    rw [c9, c8] at c10
    rw [c6] at c7
    rw [c4, c3, c2, c1] at c5
    push_cast
    linarith

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem gl (w κd : ℕ) (len d v : AE) (s : MachineState F) (P : ℕ → Prop)
    (hP : ∀ κ, P κ → κ ≠ κd ∧ κ ≠ KJ w) (hd : d.ok P) (hv : v.ok P) (hwd : KJ w ≠ κd)
    (hdC : κd ≠ KCTR) (hwC : KJ w ≠ KCTR) (N : ℕ) (hN : (I w len).eval n s.indices = N) (D V : ℕ → ℕ)
    (hD : ∀ j < N, d.ev s.indices j = D j) (hV : ∀ j < N, v.ev s.indices j = V j)
    (hinj : ∀ j < N, ∀ j' < N, D j = D j' → j = j') :
    ∃ t, Runs n inp (forLoop (KJ w) (I w len) (sI w κd d v)) s t ∧ (∀ j < N, arr t κd (D j) = V j) ∧
      (∀ i, (∀ j < N, D j ≠ i) → arr t κd i = arr s κd i) ∧
      Eff (fun _ => False) (fun κ => κ = κd ∨ κ = KJ w) s t ∧ t.cost = s.cost := by
  obtain ⟨t, r, h1, h2, e, c⟩ := genLoop_spec (n := n) (inp := inp) (KJ w) κd (I w len) d v s P hP hd hv hwd
    hwC hdC (by rw [hN]; intro j hj j' hj' h; rw [hD j hj, hD j' hj'] at h; exact hinj j hj j' hj' h)
  rw [hN] at h1 h2
  exact ⟨t, r, fun j hj => by rw [← hD j hj, ← hV j hj]; exact h1 j hj,
    fun i hi => h2 i (fun j hj => by rw [hD j hj]; exact hi j hj), e, c⟩

theorem ph2cc_spec (w : ℕ) (hw : 10 ≤ w) (u : MachineState F) (L B r2 : ℕ)
    (hlv : arr u (KLV w) 0 = L + 1) (hB : arr u (KBIG w) 0 = B) (hr2 : arr u (KR w) (2 * L + 1) = r2) :
    ∃ t, Runs n inp (ph2cc w) u t ∧
      (∀ j < r2, arr t (KCC w) j = arr u (KCOMP w) ((L + 1) * B + arr u (KCOLS w) ((2 * L + 1) * B + j))) ∧
      Eff (fun _ => False) (fun κ => κ = KCC w ∨ κ = KJ w) u t ∧ t.cost = u.cost := by
  obtain ⟨t, r, h1, -, e, c⟩ := gl (n := n) (inp := inp) w (KCC w) (eR2 w) .cv
    (.rd (KCOMP w) (.add (eLB w) (.rd (KCOLS w) (.add (eQrB w) .cv)))) u
    (fun κ => κ = KCOMP w ∨ κ = KCOLS w ∨ κ = KLV w ∨ κ = KBIG w)
    (by intro κ h; simp only [KCOMP, KCOLS, KLV, KBIG, KCC, KJ] at h ⊢; omega)
    trivial (by simp [AE.ok, eLB, eLV, eB, eQrB, eQr, eL]) (by simp) (by simp [KCTR]) (by simp [KCTR]) r2
    (by rw [eval_I_s]; simp only [eR2, eQr, eL, eLV, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub, AE.ev_add]
        rw [hlv, Nat.add_sub_cancel, hr2])
    (fun j => j) (fun j => arr u (KCOMP w) ((L + 1) * B + arr u (KCOLS w) ((2 * L + 1) * B + j)))
    (fun j _ => by simp) (fun j _ => by
      simp only [eLB, eQrB, eQr, eL, eLV, eB, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub, AE.ev_add, AE.ev_cv]
      rw [hlv, hB, Nat.add_sub_cancel]) (fun j _ j' _ h => h)
  exact ⟨t, r, h1, e, c⟩

theorem ph2idx_spec (w : ℕ) (hw : 10 ≤ w) (u : MachineState F) (L B m r1 r2 σ sf : ℕ)
    (hlv : arr u (KLV w) 0 = L + 1) (hB : arr u (KBIG w) 0 = B) (hpow : arr u (KPOW w) L = m)
    (hr1 : arr u (KR w) (2 * L) = r1) (hr2 : arr u (KR w) (2 * L + 1) = r2)
    (hσ : arr u (KSIDE w) (L + 1) = σ) (hσ1 : σ ≤ 1) (hBpos : 0 < B) (hrB : r1 + r2 < B) :
    ∃ t, Runs n inp (ph2idx w) u t ∧ arr t (KLV w) 0 = L + 2 ∧
      arr t (KR w) (2 * (L + 1) + σ) = r1 + r2 ∧
      (∀ a < r1 + r2, arr t (KROWS w) ((2 * (L + 1) + σ) * B + a) =
        if a < r1 then arr u (KROWS w) (2 * L * B + a) else m + arr u (KROWS w) ((2 * L + 1) * B + (a - r1))) ∧
      (∀ a < r1 + r2, arr t (KCOLS w) ((2 * (L + 1) + σ) * B + a) =
        if a < r1 then arr u (KCOLS w) (2 * L * B + a) else arr u (KCC w) (a - r1)) ∧
      (∀ κ i j, mat t κ i j = mat u κ i j) ∧
      WIn (AF sf B (L + 1) σ) (AI w B (L + 1) σ) u t ∧ t.cost = u.cost := by
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * (L + 1) + σ := ⟨_, rfl⟩
  rw [← hq]
  let G : MachineState F → Prop := fun t => ∀ κ, κ ≠ KSC w → κ ≠ KROWS w → κ ≠ KCOLS w → κ ≠ KJ w →
    ∀ i, arr t κ i = arr u κ i
  have G0 : G u := fun _ _ _ _ _ _ => rfl
  have Gst : ∀ t t' κd, G t → Eff (fun _ => False) (fun κ => κ = κd ∨ κ = KJ w) t t' →
      (κd = KSC w ∨ κd = KROWS w ∨ κd = KCOLS w) → G t' := by
    intro t t' κd hG he hκd κ h1 h2 h3 h4 i
    rw [he.frI κ (fun h => by
      rcases h with h | h
      · rcases hκd with h' | h' | h' <;> [exact h1 (h.trans h'); exact h2 (h.trans h'); exact h3 (h.trans h')]
      · exact h4 h) i]
    exact hG κ h1 h2 h3 h4 i
  have gLV : ∀ t, G t → arr t (KLV w) 0 = L + 1 := fun t h => (h _ (by simp) (by simp) (by simp) (by simp) 0).trans hlv
  have gB : ∀ t, G t → arr t (KBIG w) 0 = B := fun t h => (h _ (by simp) (by simp) (by simp) (by simp) 0).trans hB
  have gR : ∀ t, G t → ∀ i, arr t (KR w) i = arr u (KR w) i := fun t h => h _ (by simp) (by simp) (by simp) (by simp)
  have gS : ∀ t, G t → arr t (KSIDE w) (L + 1) = σ :=
    fun t h => (h _ (by simp) (by simp) (by simp) (by simp) _).trans hσ
  have gP : ∀ t, G t → arr t (KPOW w) L = m := fun t h => (h _ (by simp) (by simp) (by simp) (by simp) _).trans hpow
  have gC : ∀ t, G t → ∀ i, arr t (KCC w) i = arr u (KCC w) i := fun t h => h _ (by simp) (by simp) (by simp) (by simp)
  have vR1 : ∀ t, G t → ∀ j, (eR1 w).ev t.indices j = r1 := by
    intro t h j; simp only [eR1, eQl, eL, eLV, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub]
    rw [gLV t h, Nat.add_sub_cancel, gR t h, hr1]
  have vR2 : ∀ t, G t → ∀ j, (eR2 w).ev t.indices j = r2 := by
    intro t h j; simp only [eR2, eQr, eL, eLV, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub, AE.ev_add]
    rw [gLV t h, Nat.add_sub_cancel, gR t h, hr2]
  have vQlB : ∀ t, G t → ∀ j, (eQlB w).ev t.indices j = 2 * L * B := by
    intro t h j; simp only [eQlB, eQl, eL, eLV, eB, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub]
    rw [gLV t h, gB t h, Nat.add_sub_cancel]
  have vQrB : ∀ t, G t → ∀ j, (eQrB w).ev t.indices j = (2 * L + 1) * B := by
    intro t h j; simp only [eQrB, eQr, eL, eLV, eB, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_sub, AE.ev_add]
    rw [gLV t h, gB t h, Nat.add_sub_cancel]
  have vQ : ∀ t, G t → ∀ j, (eQ w).ev t.indices j = q := by
    intro t h j; simp only [eQ, eLV, AE.ev_rd, AE.ev_lit, AE.ev_mul, AE.ev_add]
    rw [gLV t h, gS t h, hq]
  have vQB : ∀ t, G t → ∀ j, (eQB w).ev t.indices j = q * B := by
    intro t h j; simp only [eQB, AE.ev_mul]; rw [vQ t h j]; simp only [eB, AE.ev_rd, AE.ev_lit]; rw [gB t h]
  have vM : ∀ t, G t → ∀ j, (eM w).ev t.indices j = m := by
    intro t h j; simp only [eM, eL, eLV, AE.ev_rd, AE.ev_lit, AE.ev_sub]; rw [gLV t h, Nat.add_sub_cancel, gP t h]
  have lR1 : ∀ t, G t → (I w (eR1 w)).eval n t.indices = r1 := fun t h => by rw [eval_I_s]; exact vR1 t h _
  have lR2 : ∀ t, G t → (I w (eR2 w)).eval n t.indices = r2 := fun t h => by rw [eval_I_s]; exact vR2 t h _
  have hqL : q ≠ 2 * L := by omega
  have hqR : q ≠ 2 * L + 1 := by omega
  have dB : ∀ x i, i < B → (x * B + i) / B = x := fun x i hi => div_ofs hBpos x i hi
  have neB : ∀ x y i j, x ≠ y → i < B → j < B → x * B + i ≠ y * B + j := by
    intro x y i j hxy hi hj h; apply hxy; rw [← dB x i hi, ← dB y j hj, h]
  have kSC : KJ w ≠ KSC w := by simp

  obtain ⟨t1, q1, m1, -, e1, c1⟩ := gl (n := n) (inp := inp) w (KSC w) (eR1 w) .cv
    (.rd (KROWS w) (.add (eQlB w) .cv)) u (fun κ => κ = KROWS w ∨ κ = KLV w ∨ κ = KBIG w)
    (by intro κ h; simp only [KROWS, KLV, KBIG, KSC, KJ] at h ⊢; omega)
    trivial (by simp [AE.ok, eQlB, eQl, eL, eLV, eB]) kSC (by simp [KCTR]) (by simp [KCTR]) r1 (lR1 u G0)
    (fun j => j) (fun j => arr u (KROWS w) (2 * L * B + j)) (fun j _ => by simp)
    (fun j _ => by simp only [AE.ev_rd, AE.ev_add, AE.ev_cv]; rw [vQlB u G0]) (fun j _ j' _ h => h)
  have G1 : G t1 := Gst u t1 _ G0 e1 (Or.inl rfl)

  obtain ⟨t2, q2, m2, m2', e2, c2⟩ := gl (n := n) (inp := inp) w (KROWS w) (eR1 w) (.add (eQB w) .cv)
    (.rd (KSC w) .cv) t1 (fun κ => κ = KSC w ∨ κ = KLV w ∨ κ = KBIG w ∨ κ = KSIDE w)
    (by intro κ h; simp only [KROWS, KLV, KBIG, KSC, KJ, KSIDE] at h ⊢; omega)
    (by simp [AE.ok, eQB, eQ, eLV, eB]) (by simp [AE.ok]) (by simp) (by simp [KCTR]) (by simp [KCTR]) r1
    (lR1 t1 G1) (fun j => q * B + j) (fun j => arr u (KROWS w) (2 * L * B + j))
    (fun j _ => by simp only [AE.ev_add, AE.ev_cv]; rw [vQB t1 G1])
    (fun j hj => by simp only [AE.ev_rd, AE.ev_cv]; exact m1 j hj) (fun j _ j' _ h => by omega)
  have G2 : G t2 := Gst t1 t2 _ G1 e2 (Or.inr (Or.inl rfl))
  have fR1 : ∀ i, arr t1 (KROWS w) i = arr u (KROWS w) i := e1.frI _ (by simp)

  obtain ⟨t3, q3, m3, -, e3, c3⟩ := gl (n := n) (inp := inp) w (KSC w) (eR2 w) .cv
    (.add (eM w) (.rd (KROWS w) (.add (eQrB w) .cv))) t2
    (fun κ => κ = KROWS w ∨ κ = KLV w ∨ κ = KBIG w ∨ κ = KPOW w)
    (by intro κ h; simp only [KROWS, KLV, KBIG, KSC, KJ, KPOW] at h ⊢; omega)
    trivial (by simp [AE.ok, eM, eQrB, eQr, eL, eLV, eB]) kSC (by simp [KCTR]) (by simp [KCTR]) r2 (lR2 t2 G2)
    (fun j => j) (fun j => m + arr u (KROWS w) ((2 * L + 1) * B + j)) (fun j _ => by simp)
    (fun j hj => by
      simp only [AE.ev_rd, AE.ev_add, AE.ev_cv]; rw [vM t2 G2, vQrB t2 G2, m2' _ (fun j' hj' => ?_), fR1]
      exact neB _ _ _ _ hqR (by omega) (by omega))
    (fun j _ j' _ h => h)
  have G3 : G t3 := Gst t2 t3 _ G2 e3 (Or.inl rfl)

  obtain ⟨t4, q4, m4, m4', e4, c4⟩ := gl (n := n) (inp := inp) w (KROWS w) (eR2 w)
    (.add (.add (eQB w) (eR1 w)) .cv) (.rd (KSC w) .cv) t3
    (fun κ => κ = KSC w ∨ κ = KLV w ∨ κ = KBIG w ∨ κ = KSIDE w ∨ κ = KR w)
    (by intro κ h; simp only [KROWS, KLV, KBIG, KSC, KJ, KSIDE, KR] at h ⊢; omega)
    (by simp [AE.ok, eQB, eQ, eLV, eB, eR1, eQl, eL]) (by simp [AE.ok]) (by simp) (by simp [KCTR]) (by simp [KCTR])
    r2 (lR2 t3 G3) (fun j => q * B + r1 + j) (fun j => m + arr u (KROWS w) ((2 * L + 1) * B + j))
    (fun j _ => by simp only [AE.ev_add, AE.ev_cv]; rw [vQB t3 G3, vR1 t3 G3])
    (fun j hj => by simp only [AE.ev_rd, AE.ev_cv]; exact m3 j hj) (fun j _ j' _ h => by omega)
  have G4 : G t4 := Gst t3 t4 _ G3 e4 (Or.inr (Or.inl rfl))
  have fR3 : ∀ i, arr t3 (KROWS w) i = arr t2 (KROWS w) i := e3.frI _ (by simp)

  have fC4 : ∀ i, arr t4 (KCOLS w) i = arr u (KCOLS w) i := fun i =>
    (e4.frI _ (by simp) i).trans ((e3.frI _ (by simp) i).trans ((e2.frI _ (by simp) i).trans (e1.frI _ (by simp) i)))
  obtain ⟨t5, q5, m5, -, e5, c5⟩ := gl (n := n) (inp := inp) w (KSC w) (eR1 w) .cv
    (.rd (KCOLS w) (.add (eQlB w) .cv)) t4 (fun κ => κ = KCOLS w ∨ κ = KLV w ∨ κ = KBIG w)
    (by intro κ h; simp only [KCOLS, KLV, KBIG, KSC, KJ] at h ⊢; omega)
    trivial (by simp [AE.ok, eQlB, eQl, eL, eLV, eB]) kSC (by simp [KCTR]) (by simp [KCTR]) r1 (lR1 t4 G4)
    (fun j => j) (fun j => arr u (KCOLS w) (2 * L * B + j)) (fun j _ => by simp)
    (fun j _ => by simp only [AE.ev_rd, AE.ev_add, AE.ev_cv]; rw [vQlB t4 G4, fC4]) (fun j _ j' _ h => h)
  have G5 : G t5 := Gst t4 t5 _ G4 e5 (Or.inl rfl)

  obtain ⟨t6, q6, m6, m6', e6, c6⟩ := gl (n := n) (inp := inp) w (KCOLS w) (eR1 w) (.add (eQB w) .cv)
    (.rd (KSC w) .cv) t5 (fun κ => κ = KSC w ∨ κ = KLV w ∨ κ = KBIG w ∨ κ = KSIDE w)
    (by intro κ h; simp only [KCOLS, KLV, KBIG, KSC, KJ, KSIDE] at h ⊢; omega)
    (by simp [AE.ok, eQB, eQ, eLV, eB]) (by simp [AE.ok]) (by simp) (by simp [KCTR]) (by simp [KCTR]) r1
    (lR1 t5 G5) (fun j => q * B + j) (fun j => arr u (KCOLS w) (2 * L * B + j))
    (fun j _ => by simp only [AE.ev_add, AE.ev_cv]; rw [vQB t5 G5])
    (fun j hj => by simp only [AE.ev_rd, AE.ev_cv]; exact m5 j hj) (fun j _ j' _ h => by omega)
  have G6 : G t6 := Gst t5 t6 _ G5 e6 (Or.inr (Or.inr rfl))

  obtain ⟨t7, q7, m7, m7', e7, c7⟩ := gl (n := n) (inp := inp) w (KCOLS w) (eR2 w)
    (.add (.add (eQB w) (eR1 w)) .cv) (.rd (KCC w) .cv) t6
    (fun κ => κ = KCC w ∨ κ = KLV w ∨ κ = KBIG w ∨ κ = KSIDE w ∨ κ = KR w)
    (by intro κ h; simp only [KCOLS, KLV, KBIG, KCC, KJ, KSIDE, KR] at h ⊢; omega)
    (by simp [AE.ok, eQB, eQ, eLV, eB, eR1, eQl, eL]) (by simp [AE.ok]) (by simp) (by simp [KCTR]) (by simp [KCTR])
    r2 (lR2 t6 G6) (fun j => q * B + r1 + j) (fun j => arr u (KCC w) j)
    (fun j _ => by simp only [AE.ev_add, AE.ev_cv]; rw [vQB t6 G6, vR1 t6 G6])
    (fun j hj => by simp only [AE.ev_rd, AE.ev_cv]; exact gC t6 G6 j) (fun j _ j' _ h => by omega)
  have G7 : G t7 := Gst t6 t7 _ G6 e7 (Or.inr (Or.inr rfl))

  have q8 := runs_setI' (n := n) (inp := inp) (KJ w) (KR w) (eQ w) (.add (eR1 w) (eR2 w)) t7
  rw [vQ t7 G7, AE.ev_add, vR1 t7 G7, vR2 t7 G7] at q8
  have q9 := runs_setI' (n := n) (inp := inp) (KJ w) (KLV w) (.lit 0) (.add (eLV w) (.lit 1))
    (setArr t7 (KR w) q (r1 + r2))
  have h8 : (AE.add (eLV w) (.lit 1)).ev (setArr t7 (KR w) q (r1 + r2)).indices
      (arr (setArr t7 (KR w) q (r1 + r2)) (KJ w) 0) = L + 2 := by
    simp only [eLV, AE.ev_add, AE.ev_rd, AE.ev_lit, arr_setArr]
    rw [if_neg (by simp), gLV t7 G7]
  rw [h8, AE.ev_lit] at q9
  have hrun : Runs n inp (ph2idx w) u (setArr (setArr t7 (KR w) q (r1 + r2)) (KLV w) 0 (L + 2)) :=
    Runs.seq q1 (Runs.seq q2 (Runs.seq q3 (Runs.seq q4 (Runs.seq q5 (Runs.seq q6 (Runs.seq q7
      (Runs.seq q8 q9)))))))

  have Etot : Eff (fun _ => False) (fun κ => κ = KSC w ∨ κ = KROWS w ∨ κ = KCOLS w ∨ κ = KJ w ∨ κ = KR w ∨
      κ = KLV w) u (setArr (setArr t7 (KR w) q (r1 + r2)) (KLV w) 0 (L + 2)) := by
    let KI : ℕ → Prop := fun κ => κ = KSC w ∨ κ = KROWS w ∨ κ = KCOLS w ∨ κ = KJ w ∨ κ = KR w ∨ κ = KLV w
    have tr : ∀ {a b c : MachineState F}, Eff (fun _ => False) KI a b → Eff (fun _ => False) KI b c →
        Eff (fun _ => False) KI a c := fun h1 h2 =>
      (h1.trans h2).mono (fun _ h => h.elim id id) (fun _ h => h.elim id id)
    have cv : ∀ {a b : MachineState F} {κd : ℕ}, (κd = KSC w ∨ κd = KROWS w ∨ κd = KCOLS w) →
        Eff (fun _ => False) (fun κ => κ = κd ∨ κ = KJ w) a b → Eff (fun _ => False) KI a b := by
      intro a b κd hκ h
      refine h.mono (fun _ h => h) (fun κ h => ?_)
      rcases h with h | h
      · subst h; rcases hκ with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    have s8 : Eff (fun _ => False) KI t7 (setArr (setArr t7 (KR w) q (r1 + r2)) (KLV w) 0 (L + 2)) :=
      ((Eff.setArr t7 (KR w) q (r1 + r2) (by simp [KCTR])).trans
        (Eff.setArr _ (KLV w) 0 (L + 2) (by simp [KCTR]; omega))).mono (fun _ h => h.elim id id)
        (fun κ h => by
          rcases h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    exact tr (cv (Or.inl rfl) e1) (tr (cv (Or.inr (Or.inl rfl)) e2) (tr (cv (Or.inl rfl) e3)
      (tr (cv (Or.inr (Or.inl rfl)) e4) (tr (cv (Or.inl rfl) e5) (tr (cv (Or.inr (Or.inr rfl)) e6)
      (tr (cv (Or.inr (Or.inr rfl)) e7) s8))))))

  have aR : ∀ i, arr (setArr (setArr t7 (KR w) q (r1 + r2)) (KLV w) 0 (L + 2)) (KROWS w) i =
      arr t4 (KROWS w) i := fun i => by
    simp only [arr_setArr]; rw [if_neg (by simp), if_neg (by simp)]
    exact (e7.frI _ (by simp) i).trans ((e6.frI _ (by simp) i).trans (e5.frI _ (by simp) i))
  have aC : ∀ i, arr (setArr (setArr t7 (KR w) q (r1 + r2)) (KLV w) 0 (L + 2)) (KCOLS w) i =
      arr t7 (KCOLS w) i := fun i => by
    simp only [arr_setArr]; rw [if_neg (by simp), if_neg (by simp)]
  have fC5 : ∀ i, arr t5 (KCOLS w) i = arr u (KCOLS w) i := fun i => (e5.frI _ (by simp) i).trans (fC4 i)
  have RR : ∀ i, (i < q * B ∨ q * B + (r1 + r2) ≤ i) →
      arr (setArr (setArr t7 (KR w) q (r1 + r2)) (KLV w) 0 (L + 2)) (KROWS w) i = arr u (KROWS w) i := by
    intro i hi
    rw [aR, m4' i (fun j hj => by omega), fR3, m2' i (fun j hj => by omega), fR1]
  have RC : ∀ i, (i < q * B ∨ q * B + (r1 + r2) ≤ i) →
      arr (setArr (setArr t7 (KR w) q (r1 + r2)) (KLV w) 0 (L + 2)) (KCOLS w) i = arr u (KCOLS w) i := by
    intro i hi
    rw [aC, m7' i (fun j hj => by omega), m6' i (fun j hj => by omega), fC5]
  refine ⟨_, hrun, by simp, by simp, fun a ha => ?_, fun a ha => ?_, fun κ i j => Etot.frF κ id i j, ?_, ?_⟩
  · rw [aR]
    split_ifs with h
    · rw [m4' _ (fun j hj => by omega), fR3, m2 a h]
    · have : q * B + a = q * B + r1 + (a - r1) := by omega
      rw [this, m4 (a - r1) (by omega)]
  · rw [aC]
    split_ifs with h
    · rw [m7' _ (fun j hj => by omega), m6 a h]
    · have : q * B + a = q * B + r1 + (a - r1) := by omega
      rw [this, m7 (a - r1) (by omega)]
  · refine ⟨fun κ i j _ => Etot.frF κ id i j, fun κ x hx => ?_, Etot.out, Etot.fresh, Etot.ctr⟩
    by_cases hk1 : κ = KROWS w
    · subst hk1
      by_cases hreg : q * B ≤ x ∧ x < q * B + (r1 + r2)
      · exfalso; apply hx; unfold AI
        right; right; right; right; right; right; right; right; right; left
        refine ⟨Or.inl rfl, Or.inr ?_⟩
        have := dB q (x - q * B) (by omega); rw [Nat.add_sub_cancel' hreg.1] at this; rw [this, hq]
      · exact RR x (by omega)
    by_cases hk2 : κ = KCOLS w
    · subst hk2
      by_cases hreg : q * B ≤ x ∧ x < q * B + (r1 + r2)
      · exfalso; apply hx; unfold AI
        right; right; right; right; right; right; right; right; right; left
        refine ⟨Or.inr rfl, Or.inr ?_⟩
        have := dB q (x - q * B) (by omega); rw [Nat.add_sub_cancel' hreg.1] at this; rw [this, hq]
      · exact RC x (by omega)
    by_cases hk3 : κ = KR w
    · subst hk3
      by_cases hxq : x = q
      · exfalso; apply hx; unfold AI
        right; right; right; right; right; right; right; right; left
        exact ⟨rfl, Or.inr (hxq.trans hq)⟩
      · simp only [arr_setArr]; rw [if_neg (by simp), if_neg (fun h => hxq h.2)]
        exact (e7.frI _ (by simp) x).trans (gR t6 G6 x)
    refine Etot.frI κ (fun h => ?_) x
    rcases h with h | h | h | h | h | h
    · apply hx; unfold AI; left; rw [h]; simp only [KSC]; omega
    · exact hk1 h
    · exact hk2 h
    · apply hx; unfold AI; left; rw [h]; simp only [KJ]; omega
    · exact hk3 h
    · apply hx; unfold AI; right; right; right; right; left; exact h
  · simp only [setArr_cost]; rw [c7, c6, c5, c4, c3, c2, c1]

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem ph2_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf H C0 B : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hBdef : B = 2 ^ H + C0 + 1)
    (L : ℕ) (s : MachineState F) (hctx : Ctx w H B s) (hlv : arr s (KLV w) 0 = L + 1) (hle : L + 1 ≤ H)
    (hcle : arr s (KC w) (L + 1) ≤ C0) (hside : arr s (KSIDE w) (L + 1) ≤ 1) (hfr : Fresh s)
    (hL : RMValid (InM sf B s (L + 1)) (2 ^ L) (arr s (KC w) (L + 1)) (Res w sf B s (2 * L)))
    (c' : ℕ) (hc' : c' + (Res w sf B s (2 * L)).r = arr s (KC w) (L + 1))
    (hcomp_lt : ∀ a < c', arr s (KCOMP w) ((L + 1) * B + a) < arr s (KC w) (L + 1))
    (hcomp_ne : ∀ a < c', ∀ b < (Res w sf B s (2 * L)).r,
      arr s (KCOMP w) ((L + 1) * B + a) ≠ (Res w sf B s (2 * L)).cols b)
    (hcomp_inj : ∀ a < c', ∀ b < c',
      arr s (KCOMP w) ((L + 1) * B + a) = arr s (KCOMP w) ((L + 1) * B + b) → a = b)
    (hX : ∀ i < 2 ^ L, ∀ j < (Res w sf B s (2 * L)).r, mat s (FX sf) ((L + 1) * B + i) j =
      ∑ k ∈ range (Res w sf B s (2 * L)).r, InM sf B s (L + 1) (2 ^ L + i) ((Res w sf B s (2 * L)).cols k) *
        (Res w sf B s (2 * L)).inv k j)
    (S : ℕ → ℕ → F)
    (hS : ∀ i < 2 ^ L, ∀ j < c', S i j =
      InM sf B s (L + 1) (2 ^ L + i) (arr s (KCOMP w) ((L + 1) * B + j)) -
      ∑ a ∈ range (Res w sf B s (2 * L)).r, mat s (FX sf) ((L + 1) * B + i) a *
        InM sf B s (L + 1) ((Res w sf B s (2 * L)).rows a) (arr s (KCOMP w) ((L + 1) * B + j)))
    (hR : RMValid S (2 ^ L) c' (Res w sf B s (2 * L + 1))) :
    ∃ t, Runs n inp (ph2 M nₘ w sf) s t ∧ arr t (KLV w) 0 = L + 2 ∧
      RMValid (InM sf B s (L + 1)) (2 ^ (L + 1)) (arr s (KC w) (L + 1))
        (Res w sf B t (2 * (L + 1) + arr s (KSIDE w) (L + 1))) ∧
      WIn (AF sf B (L + 1) (arr s (KSIDE w) (L + 1))) (AI w B (L + 1) (arr s (KSIDE w) (L + 1))) s t ∧
      (t.cost : ℝ) ≤ s.cost + (4 * max (rmK Cₘ nₘ) 0 + 4) * ((2 ^ L : ℕ) : ℝ) ^ (ω - 1) *
        ((max (2 ^ H) C0 : ℕ) : ℝ) := by
  obtain ⟨hH, hB, hpow⟩ := hctx
  have hBpos : 0 < B := by rw [hBdef]; exact Nat.succ_pos _
  have hmB : 2 ^ L < B := two_pow_lt (L := L) hBdef (by omega)
  have hr1m : arr s (KR w) (2 * L) ≤ 2 ^ L := hL.r_le_m
  have hr2m : arr s (KR w) (2 * L + 1) ≤ 2 ^ L := hR.r_le_m
  have hHB : 2 ^ (L + 1) ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) hle
  have hrB : arr s (KR w) (2 * L) + arr s (KR w) (2 * L + 1) < B := by
    rw [pow_succ] at hHB; rw [hBdef]; omega

  obtain ⟨u0, rc, hcc, ec, cc⟩ := ph2cc_spec (n := n) (inp := inp) w hw s L B _ hlv hB rfl
  have f0 : ∀ κ, κ ≠ KCC w → κ ≠ KJ w → ∀ i, arr u0 κ i = arr s κ i :=
    fun κ h1 h2 i => ec.frI κ (fun h => h.elim h1 h2) i
  have hm0 : ∀ κ i j, mat u0 κ i j = mat s κ i j := fun κ i j => ec.frF κ id i j
  have hcc' : ∀ j < arr s (KR w) (2 * L + 1), arr u0 (KCC w) j < arr s (KC w) (L + 1) := by
    intro j hj; rw [hcc j hj]; exact hcomp_lt _ (hR.cols_lt j hj)

  obtain ⟨t2, rf, W, W2, W3, V, hW, hW2, hW3, hV, hinv, hdet, ef, wf, cf⟩ :=
    ph2fld_spec (n := n) (inp := inp) M hM hω hω3 w sf hw hsf u0 L B (2 ^ L) (arr s (KC w) (L + 1))
      (arr s (KR w) (2 * L)) (arr s (KR w) (2 * L + 1)) (arr s (KSIDE w) (L + 1))
      ((f0 _ (by simp) (by simp) 0).trans hlv) ((f0 _ (by simp) (by simp) 0).trans hB)
      ((f0 _ (by simp) (by simp) L).trans (hpow L (by omega))) (f0 _ (by simp) (by simp) _)
      (f0 _ (by simp) (by simp) _) (f0 _ (by simp) (by simp) _) (f0 _ (by simp) (by simp) _) hside hmB hBpos hrB
      (fun a ha => by rw [f0 _ (by simp) (by simp)]; exact hL.rows_lt a ha)
      (fun a ha => by rw [f0 _ (by simp) (by simp)]; exact hR.rows_lt a ha) hcc' (ec.fresh hfr)
  have g2 : ∀ κ, w ≤ κ → κ < w + 40 → ∀ i, arr t2 κ i = arr u0 κ i :=
    fun κ h1 h2 i => ef.frI κ (fun h => by simp only [KCTR, KDIM, KOCT] at h; omega) i
  have g20 : ∀ κ, w ≤ κ → κ < w + 40 → κ ≠ KCC w → κ ≠ KJ w → ∀ i, arr t2 κ i = arr s κ i :=
    fun κ h1 h2 h3 h4 i => (g2 κ h1 h2 i).trans (f0 κ h3 h4 i)

  obtain ⟨t, ri, hlvT, hrT, hrowsT, hcolsT, hmatT, wi, ci⟩ :=
    ph2idx_spec (n := n) (inp := inp) w hw t2 L B (2 ^ L) (arr s (KR w) (2 * L)) (arr s (KR w) (2 * L + 1))
      (arr s (KSIDE w) (L + 1)) sf
      ((g20 _ (by simp) (by simp) (by simp) (by simp) 0).trans hlv)
      ((g20 _ (by simp) (by simp) (by simp) (by simp) 0).trans hB)
      ((g20 _ (by simp) (by simp) (by simp) (by simp) L).trans (hpow L (by omega)))
      (g20 _ (by simp) (by simp) (by simp) (by simp) _) (g20 _ (by simp) (by simp) (by simp) (by simp) _)
      (g20 _ (by simp) (by simp) (by simp) (by simp) _) hside hBpos hrB
  have hrun : Runs n inp (ph2 M nₘ w sf) s t := Runs.seq rc (Runs.seq rf ri)
  have hROWS : ∀ i, arr t2 (KROWS w) i = arr s (KROWS w) i := g20 _ (by simp) (by simp) (by simp) (by simp)
  have hCOLS : ∀ i, arr t2 (KCOLS w) i = arr s (KCOLS w) i := g20 _ (by simp) (by simp) (by simp) (by simp)
  have hCC : ∀ i, arr t2 (KCC w) i = arr u0 (KCC w) i := g2 _ (by simp) (by simp)
  refine ⟨t, hrun, hlvT, ?_, ?_, ?_⟩
  · have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    rw [h2]
    refine rm_merge (InM sf B s (L + 1)) (2 ^ L) (arr s (KC w) (L + 1)) c' (Res w sf B s (2 * L)) hL
      (fun a => arr s (KCOMP w) ((L + 1) * B + a)) hc' hcomp_lt hcomp_ne hcomp_inj
      (fun i j => mat s (FX sf) ((L + 1) * B + i) j) hX S hS (Res w sf B s (2 * L + 1)) hR W W2 W3 V
      ?_ ?_ ?_ ?_ (Res w sf B t (2 * (L + 1) + arr s (KSIDE w) (L + 1))) hrT ?_ ?_ ?_ ?_
    · intro i hi j hj; rw [hW i hi j hj]; simp only [Res, InM, hm0, f0 (KROWS w) (by simp) (by simp), hcc j hj]
    · intro i hi j hj; rw [hW2 i hi j hj]; simp only [Res, hm0]
    · intro i hi j hj; rw [hW3 i hi j hj]; simp only [Res, hm0, f0 (KROWS w) (by simp) (by simp)]
    · intro i hi j hj; rw [hV i hi j hj]; simp only [Res, hm0, f0 (KROWS w) (by simp) (by simp)]
    · intro a ha
      have ha' : a < arr s (KR w) (2 * L) + arr s (KR w) (2 * L + 1) := hrT ▸ ha
      show arr t (KROWS w) ((2 * (L + 1) + arr s (KSIDE w) (L + 1)) * B + a) =
        if a < arr s (KR w) (2 * L) then arr s (KROWS w) (2 * L * B + a)
        else 2 ^ L + arr s (KROWS w) ((2 * L + 1) * B + (a - arr s (KR w) (2 * L)))
      rw [hrowsT a ha', hROWS, hROWS]
    · intro a ha
      have ha' : a < arr s (KR w) (2 * L) + arr s (KR w) (2 * L + 1) := hrT ▸ ha
      show arr t (KCOLS w) ((2 * (L + 1) + arr s (KSIDE w) (L + 1)) * B + a) =
        if a < arr s (KR w) (2 * L) then arr s (KCOLS w) (2 * L * B + a)
        else arr s (KCOMP w) ((L + 1) * B + arr s (KCOLS w) ((2 * L + 1) * B + (a - arr s (KR w) (2 * L))))
      rw [hcolsT a ha', hCOLS]
      split_ifs with h
      · rfl
      · rw [hCC, hcc _ (by omega)]
    · intro a ha b hb
      have ha' : a < arr s (KR w) (2 * L) + arr s (KR w) (2 * L + 1) := hrT ▸ ha
      have hb' : b < arr s (KR w) (2 * L) + arr s (KR w) (2 * L + 1) := hrT ▸ hb
      show mat t (FINV sf) ((2 * (L + 1) + arr s (KSIDE w) (L + 1)) * B + a) b =
        if a < arr s (KR w) (2 * L) then (if b < arr s (KR w) (2 * L) then
          mat s (FINV sf) (2 * L * B + a) b + W3 a b else - W2 a (b - arr s (KR w) (2 * L)))
        else (if b < arr s (KR w) (2 * L) then - V (a - arr s (KR w) (2 * L)) b
          else mat s (FINV sf) ((2 * L + 1) * B + (a - arr s (KR w) (2 * L))) (b - arr s (KR w) (2 * L)))
      rw [hmatT, hinv a ha' b hb']
      simp only [hm0]
    · simp only [Res]; rw [hmatT, hdet, hm0, hm0]
  · exact (win_idx ec (fun κ h x => by
      unfold AI; left; rcases h with h | h <;> (rw [h]; simp))).trans (wf.trans wi)
  · rw [ci]; rw [cc] at cf
    have hW1 : 2 ^ L ≤ max (2 ^ H) C0 :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (le_max_left _ _)
    have hm1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have hW0 : 1 ≤ max (2 ^ H) C0 := le_trans hm1 hW1
    set r1 := arr s (KR w) (2 * L)
    set r2 := arr s (KR w) (2 * L + 1)
    set Y : ℝ := ((2 ^ L : ℕ) : ℝ) ^ (ω - 1) * ((max (2 ^ H) C0 : ℕ) : ℝ) with hY
    have hK : rmK Cₘ nₘ ≤ max (rmK Cₘ nₘ) 0 := le_max_left _ _
    have hK0 : (0 : ℝ) ≤ max (rmK Cₘ nₘ) 0 := le_max_right _ _
    have E : ∀ a b c : ℕ, a ≤ 2 ^ L → b ≤ 2 ^ L → c ≤ 2 ^ L →
        rmK Cₘ nₘ * fb ω a b c ≤ max (rmK Cₘ nₘ) 0 * Y := fun a b c ha hb hc =>
      le_trans (mul_le_mul_of_nonneg_right hK (fb_nonneg ω a b c))
        (mul_le_mul_of_nonneg_left (fb_le hω ha hb (hc.trans hW1) hW1) hK0)
    have e1 := E r1 r1 r2 hr1m hr1m hr2m
    have e2 := E r1 r2 r2 hr1m hr2m hr2m
    have e3 := E r1 r2 r1 hr1m hr2m hr1m
    have e4 := E r2 r2 r1 hr2m hr2m hr1m
    have l1 := lin_le hω hr1m (hr1m.trans hW1)
    have l2 := lin_le hω hr1m (hr2m.trans hW1)
    have l3 := lin_le hω hr2m (hr1m.trans hW1)
    have l4 := lin_le (a := 1) (b := 1) hω hm1 hW0
    have hc : ((r1 * r1 + r1 * r2 + r2 * r1 + 1 : ℕ) : ℝ) =
        ((r1 * r1 : ℕ) : ℝ) + ((r1 * r2 : ℕ) : ℝ) + ((r2 * r1 : ℕ) : ℝ) + ((1 * 1 : ℕ) : ℝ) := by push_cast; ring
    have hfin : (4 * max (rmK Cₘ nₘ) 0 + 4) * ((2 ^ L : ℕ) : ℝ) ^ (ω - 1) * ((max (2 ^ H) C0 : ℕ) : ℝ) =
        4 * (max (rmK Cₘ nₘ) 0 * Y) + 4 * Y := by rw [hY]; ring
    rw [hfin]; rw [hc] at cf
    linarith

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

theorem nAF {sf B ℓ σ κ x y : ℕ} (hsf : 10 ≤ sf)
    (h : (κ = FIN sf ∧ ℓ ≤ x / B) ∨ (κ = FX sf ∧ ℓ < x / B) ∨
      (κ = FINV sf ∧ 2 * ℓ ≤ x / B ∧ x / B ≠ 2 * ℓ + σ) ∨ (κ = FDET sf ∧ 2 * ℓ ≤ x ∧ x ≠ 2 * ℓ + σ)) :
    ¬ AF sf B ℓ σ κ x y := by
  unfold AF; generalize x / B = d at h ⊢; simp only [FIN, FX, FINV, FDET, KBUF, KOBUF] at h ⊢; omega

theorem nAI {w B ℓ σ κ x : ℕ} (hw : 10 ≤ w)
    (h : (κ = KPH w ∧ ℓ < x) ∨ (κ = KSIDE w ∧ ℓ ≤ x) ∨ (κ = KC w ∧ ℓ ≤ x) ∨
      (κ = KR w ∧ 2 * ℓ ≤ x ∧ x ≠ 2 * ℓ + σ) ∨
      ((κ = KROWS w ∨ κ = KCOLS w) ∧ 2 * ℓ ≤ x / B ∧ x / B ≠ 2 * ℓ + σ) ∨ (κ = KCOMP w ∧ ℓ < x / B) ∨
      κ = KH w ∨ κ = KBIG w ∨ κ = KPOW w ∨ κ = KC0 w) :
    ¬ AI w B ℓ σ κ x := by
  unfold AI; generalize x / B = d at h ⊢
  simp only [KCTR, KDIM, KOCT, KLV, KPH, KSIDE, KC, KR, KROWS, KCOLS, KCOMP, KH, KBIG, KPOW, KC0] at h ⊢; omega

section
variable {F : Type*} [Field F]

theorem pInM {sf B ℓ σ : ℕ} {AI' : ℕ → ℕ → Prop} (hsf : 10 ≤ sf) {s t : MachineState F}
    (hW : WIn (AF sf B ℓ σ) AI' s t) (ℓ' : ℕ) (hℓ : ℓ ≤ ℓ') (i : ℕ) (hi : i < B) (j : ℕ) :
    InM sf B t ℓ' i j = InM sf B s ℓ' i j :=
  hW.f _ _ _ (nAF hsf (Or.inl ⟨rfl, by rw [div_ofs (by omega) ℓ' i hi]; exact hℓ⟩))

theorem pFX {sf B ℓ σ : ℕ} {AI' : ℕ → ℕ → Prop} (hsf : 10 ≤ sf) {s t : MachineState F}
    (hW : WIn (AF sf B ℓ σ) AI' s t) (ℓ' : ℕ) (hℓ : ℓ < ℓ') (i : ℕ) (hi : i < B) (j : ℕ) :
    mat t (FX sf) (ℓ' * B + i) j = mat s (FX sf) (ℓ' * B + i) j :=
  hW.f _ _ _ (nAF hsf (Or.inr (Or.inl ⟨rfl, by rw [div_ofs (by omega) ℓ' i hi]; exact hℓ⟩)))

theorem pCOMP {w B ℓ σ : ℕ} {AF' : ℕ → ℕ → ℕ → Prop} (hw : 10 ≤ w) {s t : MachineState F}
    (hW : WIn AF' (AI w B ℓ σ) s t) (ℓ' : ℕ) (hℓ : ℓ < ℓ') (i : ℕ) (hi : i < B) :
    arr t (KCOMP w) (ℓ' * B + i) = arr s (KCOMP w) (ℓ' * B + i) :=
  hW.i _ _ (nAI hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨rfl, by rw [div_ofs (by omega) ℓ' i hi]; exact hℓ⟩)))))))

theorem pIdx {w B ℓ σ : ℕ} {AF' : ℕ → ℕ → ℕ → Prop} (hw : 10 ≤ w) {s t : MachineState F}
    (hW : WIn AF' (AI w B ℓ σ) s t) (κ x : ℕ)
    (h : (κ = KPH w ∧ ℓ < x) ∨ (κ = KSIDE w ∧ ℓ ≤ x) ∨ (κ = KC w ∧ ℓ ≤ x) ∨ (κ = KH w ∨ κ = KBIG w ∨ κ = KPOW w ∨ κ = KC0 w)) :
    arr t κ x = arr s κ x := by
  refine hW.i _ _ (nAI hw ?_)
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))

theorem rv_keep {w sf B ℓ σ : ℕ} (hw : 10 ≤ w) (hsf : 10 ≤ sf) {s t : MachineState F}
    (hW : WIn (AF sf B ℓ σ) (AI w B ℓ σ) s t) {q : ℕ} (h1 : 2 * ℓ ≤ q) (h2 : q ≠ 2 * ℓ + σ)
    {A : ℕ → ℕ → F} {m c : ℕ} (hmB : m < B) (h : RMValid A m c (Res w sf B s q)) :
    RMValid A m c (Res w sf B t q) := by
  have hr := h.r_le_m
  have hB : 0 < B := by omega
  have dq : ∀ a, a < arr s (KR w) q → (q * B + a) / B = q := fun a ha =>
    div_ofs hB q a (by simp only [Res] at hr; omega)
  refine RMValid.congr h (fun _ _ _ _ => rfl) ?_ ?_ ?_ ?_ ?_
  · exact hW.i _ _ (nAI hw (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩)))))
  · intro a ha
    exact hW.i _ _ (nAI hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, by rw [dq a ha]; exact h1,
      by rw [dq a ha]; exact h2⟩))))))
  · intro a ha
    exact hW.i _ _ (nAI hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, by rw [dq a ha]; exact h1,
      by rw [dq a ha]; exact h2⟩))))))
  · intro a ha b _
    exact hW.f _ _ _ (nAF hsf (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [dq a ha]; exact h1, by rw [dq a ha]; exact h2⟩))))
  · exact hW.f _ _ _ (nAF hsf (Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2⟩))))

end

section
variable {F : Type*} [Field F] [DecidableEq F]

inductive Steps (n : ℕ) (inp : List F) (M : AlgebraicProgram F) (nₘ w sf : ℕ) :
    MachineState F → MachineState F → Prop
  | refl (s : MachineState F) : Steps n inp M nₘ w sf s s
  | step {s t u : MachineState F} : (mainCond w).eval n s.indices ≠ 0 → Runs n inp (body M nₘ w sf) s t →
      Steps n inp M nₘ w sf t u → Steps n inp M nₘ w sf s u

variable {n : ℕ} {inp : List F} {M : AlgebraicProgram F} {nₘ w sf : ℕ}

theorem Steps.trans {s t u : MachineState F} (h1 : Steps n inp M nₘ w sf s t) (h2 : Steps n inp M nₘ w sf t u) :
    Steps n inp M nₘ w sf s u := by
  induction h1 with
  | refl => exact h2
  | step hc hr _ ih => exact Steps.step hc hr (ih h2)

theorem Steps.single {s t : MachineState F} (hc : (mainCond w).eval n s.indices ≠ 0)
    (hr : Runs n inp (body M nₘ w sf) s t) : Steps n inp M nₘ w sf s t := Steps.step hc hr (Steps.refl t)

theorem Steps.loop {s t u : MachineState F} (h : Steps n inp M nₘ w sf s t)
    (hr : Runs n inp (mainLoop M nₘ w sf) t u) : Runs n inp (mainLoop M nₘ w sf) s u := by
  induction h with
  | refl => exact hr
  | step hc hb _ ih => exact Runs.loop_step hc hb (ih hr)

theorem cond_ne {s : MachineState F} {ℓ H : ℕ} (hlv : arr s (KLV w) 0 = ℓ) (hH : arr s (KH w) 0 = H)
    (hℓ : ℓ ≤ H) : (mainCond w).eval n s.indices ≠ 0 := by
  rw [mainCond, eval_I_s]; simp only [eLV, AE.ev_lt, AE.ev_rd, AE.ev_lit, AE.ev_add]
  simp only [hlv, hH]; split_ifs <;> omega

theorem cond_eq {s : MachineState F} {H : ℕ} (hlv : arr s (KLV w) 0 = H + 1) (hH : arr s (KH w) 0 = H) :
    (mainCond w).eval n s.indices = 0 := by
  rw [mainCond, eval_I_s]; simp only [eLV, AE.ev_lt, AE.ev_rd, AE.ev_lit, AE.ev_add]
  simp only [hlv, hH]; split_ifs <;> omega

theorem body_leaf {s t : MachineState F} (hlv : arr s (KLV w) 0 = 0) (hph : arr s (KPH w) 0 = 0)
    (h : Runs n inp (leaf w sf) s t) : Runs n inp (body M nₘ w sf) s t := by
  refine Runs.branch_pos ?_ (Runs.branch_pos ?_ h)
  · rw [eval_I_s]; simp only [eLV, AE.ev_eq, AE.ev_rd, AE.ev_lit]; simp only [hlv, hph]; split_ifs <;> omega
  · rw [eval_I_s]; simp only [eLV, AE.ev_eq, AE.ev_rd, AE.ev_lit]; simp only [hlv]; split_ifs <;> omega

theorem body_ph0 {s t : MachineState F} {L : ℕ} (hlv : arr s (KLV w) 0 = L + 1) (hph : arr s (KPH w) (L + 1) = 0)
    (h : Runs n inp (ph0 w sf) s t) : Runs n inp (body M nₘ w sf) s t := by
  refine Runs.branch_pos ?_ (Runs.branch_neg ?_ h)
  · rw [eval_I_s]; simp only [eLV, AE.ev_eq, AE.ev_rd, AE.ev_lit]; simp only [hlv, hph]; split_ifs <;> omega
  · rw [eval_I_s]; simp only [eLV, AE.ev_eq, AE.ev_rd, AE.ev_lit]; simp only [hlv]; split_ifs <;> omega

theorem body_ph1 {s t : MachineState F} {L : ℕ} (hlv : arr s (KLV w) 0 = L + 1) (hph : arr s (KPH w) (L + 1) = 1)
    (h : Runs n inp (ph1 M nₘ w sf) s t) : Runs n inp (body M nₘ w sf) s t := by
  refine Runs.branch_neg ?_ (Runs.branch_pos ?_ h)
  · rw [eval_I_s]; simp only [eLV, AE.ev_eq, AE.ev_rd, AE.ev_lit]; simp only [hlv, hph]; split_ifs <;> omega
  · rw [eval_I_s]; simp only [eLV, AE.ev_eq, AE.ev_rd, AE.ev_lit]; simp only [hlv, hph]; split_ifs <;> omega

theorem body_ph2 {s t : MachineState F} {L : ℕ} (hlv : arr s (KLV w) 0 = L + 1) (hph : arr s (KPH w) (L + 1) = 2)
    (h : Runs n inp (ph2 M nₘ w sf) s t) : Runs n inp (body M nₘ w sf) s t := by
  refine Runs.branch_neg ?_ (Runs.branch_neg ?_ h)
  · rw [eval_I_s]; simp only [eLV, AE.ev_eq, AE.ev_rd, AE.ev_lit]; simp only [hlv, hph]; split_ifs <;> omega
  · rw [eval_I_s]; simp only [eLV, AE.ev_eq, AE.ev_rd, AE.ev_lit]; simp only [hlv, hph]; split_ifs <;> omega

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

section
variable {F : Type*} [Field F] [DecidableEq F] {n : ℕ} {inp : List F}

theorem node_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf H C0 B : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (hBdef : B = 2 ^ H + C0 + 1)
    (K : ℝ) (hK3 : 3 ≤ K) (hK : 2 * K + (6 * max (rmK Cₘ nₘ) 0 + 5) ≤ K * (2 : ℝ) ^ (ω - 1)) :
    ∀ ℓ, ∀ s : MachineState F, Pre w H C0 B ℓ s → ∃ t, Steps n inp M nₘ w sf s t ∧
      arr t (KLV w) 0 = ℓ + 1 ∧
      RMValid (InM sf B s ℓ) (2 ^ ℓ) (arr s (KC w) ℓ) (Res w sf B t (2 * ℓ + arr s (KSIDE w) ℓ)) ∧
      WIn (AF sf B ℓ (arr s (KSIDE w) ℓ)) (AI w B ℓ (arr s (KSIDE w) ℓ)) s t ∧
      (t.cost : ℝ) ≤ s.cost + K * ((2 ^ ℓ : ℕ) : ℝ) ^ (ω - 1) * ((max (2 ^ H) C0 : ℕ) : ℝ) := by
  have hWr1 : (1 : ℝ) ≤ ((max (2 ^ H) C0 : ℕ) : ℝ) := by
    have : 1 ≤ max (2 ^ H) C0 := le_trans Nat.one_le_two_pow (le_max_left _ _)
    exact_mod_cast this
  have hBpos : 0 < B := by rw [hBdef]; exact Nat.succ_pos _
  intro ℓ
  induction ℓ with
  | zero =>
    intro s hp
    obtain ⟨t, r, hlv1, hv, hW, hc⟩ := leaf_spec (n := n) (inp := inp) w sf H C0 B hw hsf hBdef s hp
    refine ⟨t, Steps.single (cond_ne hp.lv hp.ctx.hH (Nat.zero_le H)) (body_leaf hp.lv hp.ph r),
      by rw [hlv1], hv, hW, ?_⟩
    have hWC : ((C0 : ℕ) : ℝ) ≤ ((max (2 ^ H) C0 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have hc' : (t.cost : ℝ) ≤ s.cost + ((C0 : ℕ) : ℝ) + 2 := by exact_mod_cast hc
    simp only [pow_zero, Nat.cast_one, Real.one_rpow, mul_one]
    nlinarith
  | succ L ih =>
    intro s hp
    obtain ⟨hctx, hlv, hph, hle, hcle, hside, hfr⟩ := hp
    have hmB : 2 ^ L < B := two_pow_lt (L := L) hBdef (by omega)
    have h2B : 2 ^ (L + 1) < B := two_pow_lt (L := L + 1) hBdef hle
    have h2L : 2 ^ L + 2 ^ L < B := by rw [pow_succ] at h2B; omega

    obtain ⟨t1, r01, hp1, hs1, hc1, hin1, hph1, W01, c01⟩ :=
      ph0_spec (n := n) (inp := inp) w sf H C0 B hw hsf hBdef L s ⟨hctx, hlv, hph, hle, hcle, hside, hfr⟩

    obtain ⟨t2, S12, hlv2, hv2, W12, c12⟩ := ih t1 hp1
    rw [hs1] at hv2 W12
    rw [Nat.add_zero, hc1] at hv2
    have hctx2 : Ctx w H B t2 := Ctx.of_win hw hp1.ctx W12
    have hph2 : arr t2 (KPH w) (L + 1) = 1 := by
      rw [pIdx hw W12 _ _ (Or.inl ⟨rfl, by omega⟩)]; exact hph1
    have hC2 : arr t2 (KC w) (L + 1) = arr s (KC w) (L + 1) := by
      rw [pIdx hw W12 _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))),
        pIdx hw W01 _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, le_rfl⟩)))]
    have hS2 : arr t2 (KSIDE w) (L + 1) = arr s (KSIDE w) (L + 1) := by
      rw [pIdx hw W12 _ _ (Or.inr (Or.inl ⟨rfl, by omega⟩)), pIdx hw W01 _ _ (Or.inr (Or.inl ⟨rfl, le_rfl⟩))]
    have hIn2 : ∀ i < B, ∀ j, InM sf B t2 (L + 1) i j = InM sf B s (L + 1) i j := fun i hi j => by
      rw [pInM hsf W12 (L + 1) (by omega) i hi j, pInM hsf W01 (L + 1) le_rfl i hi j]
    have hval : RMValid (InM sf B t2 (L + 1)) (2 ^ L) (arr t2 (KC w) (L + 1)) (Res w sf B t2 (2 * L)) := by
      rw [hC2]
      exact RMValid.congr hv2 (fun i hi j hj => by rw [hIn2 i (by omega) j, hin1 i hi j hj]) rfl
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) rfl

    obtain ⟨t3, r23, hp3, hs3, hph3, hcc3, hcl3, hne3, hinj3, hX3, hS3, hRes3, W23, c23⟩ :=
      ph1_spec (n := n) (inp := inp) M hM hω hω3 w sf H C0 B hw hsf hBdef L t2 hctx2 hlv2 hle
        (by rw [hC2]; exact hcle) (by rw [hS2]; exact hside) (W12.fresh (W01.fresh hfr)) hval
    rw [hS2] at W23

    obtain ⟨t4, S34, hlv4, hv4, W34, c34⟩ := ih t3 hp3
    rw [hs3] at hv4 W34
    have hctx4 : Ctx w H B t4 := Ctx.of_win hw hp3.ctx W34
    have hph4 : arr t4 (KPH w) (L + 1) = 2 := by
      rw [pIdx hw W34 _ _ (Or.inl ⟨rfl, by omega⟩)]; exact hph3
    have hC4 : arr t4 (KC w) (L + 1) = arr s (KC w) (L + 1) := by
      rw [pIdx hw W34 _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))),
        pIdx hw W23 _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, le_rfl⟩))), hC2]
    have hS4 : arr t4 (KSIDE w) (L + 1) = arr s (KSIDE w) (L + 1) := by
      rw [pIdx hw W34 _ _ (Or.inr (Or.inl ⟨rfl, by omega⟩)), pIdx hw W23 _ _ (Or.inr (Or.inl ⟨rfl, le_rfl⟩)), hS2]
    have hIn4 : ∀ i < B, ∀ j, InM sf B t4 (L + 1) i j = InM sf B t2 (L + 1) i j := fun i hi j => by
      rw [pInM hsf W34 (L + 1) (by omega) i hi j, pInM hsf W23 (L + 1) le_rfl i hi j]
    have hr1m : (Res w sf B t2 (2 * L)).r ≤ 2 ^ L := hval.r_le_m

    have fR : arr t4 (KR w) (2 * L) = arr t2 (KR w) (2 * L) := by
      rw [W34.i _ _ (nAI hw (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, le_rfl, by omega⟩)))))]
      exact congrArg RMRes.r (hRes3 (2 * L))
    have dq : ∀ a < B, (2 * L * B + a) / B = 2 * L := fun a ha => div_ofs hBpos _ a ha
    have fRows : ∀ a < B, arr t4 (KROWS w) (2 * L * B + a) = arr t2 (KROWS w) (2 * L * B + a) := by
      intro a ha
      rw [W34.i _ _ (nAI hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, by rw [dq a ha],
        by rw [dq a ha]; omega⟩))))))]
      exact congrArg (fun R => R.rows a) (hRes3 (2 * L))
    have fCols : ∀ a < B, arr t4 (KCOLS w) (2 * L * B + a) = arr t2 (KCOLS w) (2 * L * B + a) := by
      intro a ha
      rw [W34.i _ _ (nAI hw (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, by rw [dq a ha],
        by rw [dq a ha]; omega⟩))))))]
      exact congrArg (fun R => R.cols a) (hRes3 (2 * L))
    have fInv : ∀ a < B, ∀ b, mat t4 (FINV sf) (2 * L * B + a) b = mat t2 (FINV sf) (2 * L * B + a) b := by
      intro a ha b
      rw [W34.f _ _ _ (nAF hsf (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [dq a ha], by rw [dq a ha]; omega⟩))))]
      exact congrArg (fun R => R.inv a b) (hRes3 (2 * L))
    have fDet : mat t4 (FDET sf) (2 * L) 0 = mat t2 (FDET sf) (2 * L) 0 := by
      rw [W34.f _ _ _ (nAF hsf (Or.inr (Or.inr (Or.inr ⟨rfl, le_rfl, by omega⟩))))]
      exact congrArg RMRes.det (hRes3 (2 * L))
    have hr4 : (Res w sf B t4 (2 * L)).r = (Res w sf B t2 (2 * L)).r := fR
    have hL4 : RMValid (InM sf B t4 (L + 1)) (2 ^ L) (arr t4 (KC w) (L + 1)) (Res w sf B t4 (2 * L)) := by
      rw [hC4, ← hC2]
      exact RMValid.congr hval (fun i hi j _ => hIn4 i (by omega) j) fR
        (fun a ha => fRows a (by omega)) (fun a ha => fCols a (by omega))
        (fun a ha b _ => fInv a (by omega) b) fDet
    have hCOMP : ∀ a < B, arr t4 (KCOMP w) ((L + 1) * B + a) = arr t3 (KCOMP w) ((L + 1) * B + a) :=
      fun a ha => pCOMP hw W34 (L + 1) (by omega) a ha
    have hFX : ∀ i < B, ∀ j, mat t4 (FX sf) ((L + 1) * B + i) j = mat t3 (FX sf) ((L + 1) * B + i) j :=
      fun i hi j => pFX hsf W34 (L + 1) (by omega) i hi j
    have hcB : arr s (KC w) (L + 1) < B := by rw [hBdef]; have := Nat.zero_le (2 ^ H); omega
    have hc3B : arr t3 (KC w) L < B := by have := hp3.cle; rw [hBdef]; have := Nat.zero_le (2 ^ H); omega

    obtain ⟨t5, r45, hlv5, hv5, W45, c45⟩ :=
      ph2_spec (n := n) (inp := inp) M hM hω hω3 w sf H C0 B hw hsf hBdef L t4 hctx4 hlv4 hle
        (by rw [hC4]; exact hcle) (by rw [hS4]; exact hside) (W34.fresh hp3.fresh) hL4 (arr t3 (KC w) L)
        (by rw [hr4, hC4, ← hC2]; exact hcc3)
        (fun a ha => by rw [hCOMP a (by omega), hC4, ← hC2]; exact hcl3 a ha)
        (fun a ha b hb => by
          rw [hr4] at hb
          show arr t4 (KCOMP w) ((L + 1) * B + a) ≠ arr t4 (KCOLS w) (2 * L * B + b)
          rw [hCOMP a (by omega), fCols b (by omega)]; exact hne3 a ha b hb)
        (fun a ha b hb h => by rw [hCOMP a (by omega), hCOMP b (by omega)] at h; exact hinj3 a ha b hb h)
        (fun i hi j hj => by
          rw [hr4] at hj ⊢
          rw [hFX i (by omega) j, hX3 i hi j hj]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [mem_range] at hk
          show InM sf B t2 (L + 1) (2 ^ L + i) (arr t2 (KCOLS w) (2 * L * B + k)) * mat t2 (FINV sf) (2 * L * B + k) j =
            InM sf B t4 (L + 1) (2 ^ L + i) (arr t4 (KCOLS w) (2 * L * B + k)) * mat t4 (FINV sf) (2 * L * B + k) j
          rw [fCols k (by omega), fInv k (by omega), hIn4 _ (by omega)])
        (InM sf B t3 L)
        (fun i hi j hj => by
          rw [hS3 i hi j hj, hr4, hCOMP j (by omega), hIn4 _ (by omega)]
          congr 1
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [mem_range] at hk
          show mat t3 (FX sf) ((L + 1) * B + i) k * InM sf B t2 (L + 1) (arr t2 (KROWS w) (2 * L * B + k))
              (arr t3 (KCOMP w) ((L + 1) * B + j)) =
            mat t4 (FX sf) ((L + 1) * B + i) k * InM sf B t4 (L + 1) (arr t4 (KROWS w) (2 * L * B + k))
              (arr t3 (KCOMP w) ((L + 1) * B + j))
          rw [hFX i (by omega) k, fRows k (by omega), hIn4 _ (by have : arr t2 (KROWS w) (2 * L * B + k) < 2 ^ L := hval.rows_lt k hk; omega)])
        hv4
    rw [hC4, hS4] at hv5
    rw [hS4] at W45
    refine ⟨t5, ?_, by rw [hlv5], ?_, ?_, ?_⟩
    · exact Steps.step (cond_ne hlv hctx.hH hle) (body_ph0 hlv hph r01)
        (S12.trans (Steps.step (cond_ne hlv2 hctx2.hH hle) (body_ph1 hlv2 hph2 r23)
          (S34.trans (Steps.single (cond_ne hlv4 hctx4.hH hle) (body_ph2 hlv4 hph4 r45)))))
    · exact RMValid.congr hv5 (fun i hi j _ => by rw [hIn4 i (by omega) j, hIn2 i (by omega) j]) rfl
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl) rfl
    · exact W01.trans ((W12.mono (AF_mono (by norm_num)) (AI_mono (by norm_num))).trans
        (W23.trans ((W34.mono (AF_mono (by norm_num)) (AI_mono (by norm_num))).trans W45)))
    · set X : ℝ := ((2 ^ L : ℕ) : ℝ) ^ (ω - 1) with hX
      set Wr : ℝ := ((max (2 ^ H) C0 : ℕ) : ℝ) with hWr
      have hX0 : 0 ≤ X := by positivity
      have hY0 : 0 ≤ X * Wr := mul_nonneg hX0 (by positivity)
      have hp2 : ((2 ^ (L + 1) : ℕ) : ℝ) ^ (ω - 1) = (2 : ℝ) ^ (ω - 1) * X := by
        have : ((2 ^ (L + 1) : ℕ) : ℝ) = 2 * ((2 ^ L : ℕ) : ℝ) := by push_cast; ring
        rw [this, Real.mul_rpow (by norm_num) (by positivity)]
      rw [hp2]
      have key := mul_le_mul_of_nonneg_right hK hY0
      have c01' : (t1.cost : ℝ) = s.cost := by exact_mod_cast c01
      nlinarith [c12, c23, c34, c45, key, c01']

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
namespace RK
open OddPermSum.Evaluation

@[simp] def KAK (w : ℕ) : ℕ := w + 19

def eHH (w : ℕ) : AE := .rd (KH w) (.lit 0)
def eT2 (w : ℕ) : AE := .mul (.lit 2) (eHH w)
def eRT (w : ℕ) : AE := .rd (KR w) (eT2 w)
def eTB (w : ℕ) : AE := .mul (eT2 w) (.rd (KBIG w) (.lit 0))

section
variable {F : Type*} [Field F] [DecidableEq F]

def setupA (w : ℕ) (κA h c : IndexExpr) : AlgebraicProgram F := seqs [
  .setIndex (IE.ia (Kl w (KH w)) (Kl w 0)) h,
  .setIndex (IE.ia (Kl w (KC0 w)) (Kl w 0)) c,
  .setIndex (IE.ia (Kl w (KAK w)) (Kl w 0)) κA]

def powLoop (w : ℕ) : AlgebraicProgram F :=
  forLoop (KJ w) (I w (eHH w)) (sI w (KPOW w) (.add .cv (.lit 1)) (.mul (.lit 2) (.rd (KPOW w) .cv)))

def setupB (w sf : ℕ) : AlgebraicProgram F := seqs [
  sI w (KPOW w) (.lit 0) (.lit 1),
  powLoop w,
  sI w (KBIG w) (.lit 0) (.add (.add (.rd (KPOW w) (eHH w)) (.rd (KC0 w) (.lit 0))) (.lit 1)),
  mcopy (WS w) (Kl w (FIN sf)) (I w (.rd (KAK w) (.lit 0))) (I w (.rd (KPOW w) (eHH w))) (I w (.rd (KC0 w) (.lit 0)))
    (I w (.mul (eHH w) (.rd (KBIG w) (.lit 0)))) (Kl w 0) (Kl w 0) (Kl w 0),
  sI w (KC w) (eHH w) (.rd (KC0 w) (.lit 0)),
  sI w (KPH w) (eHH w) (.lit 0),
  sI w (KSIDE w) (eHH w) (.lit 0),
  sI w (KLV w) (.lit 0) (eHH w)]

def outP (w sf kr krows kcols kinv kdet : ℕ) : AlgebraicProgram F := seqs [
  sI w kr (.lit 0) (eRT w),
  forLoop (KJ w) (I w (eRT w)) (sI w krows .cv (.rd (KROWS w) (.add (eTB w) .cv))),
  forLoop (KJ w) (I w (eRT w)) (sI w kcols .cv (.rd (KCOLS w) (.add (eTB w) .cv))),
  mcopy (WS w) (Kl w kinv) (Kl w (FINV sf)) (I w (eRT w)) (I w (eRT w)) (Kl w 0) (Kl w 0) (I w (eTB w)) (Kl w 0),
  .copy (IE.fa (Kl w kdet) (Kl w 0) (Kl w 0)) (IE.fa (Kl w (FDET sf)) (I w (eT2 w)) (Kl w 0))]

noncomputable def topProg (M : AlgebraicProgram F) (nₘ w sf : ℕ) (κA h c : IndexExpr)
    (kr krows kcols kinv kdet : ℕ) : AlgebraicProgram F :=
  seqs [setupA w κA h c, setupB w sf, mainLoop M nₘ w sf, outP w sf kr krows kcols kinv kdet]

variable {n : ℕ} {inp : List F}

theorem mcopyX_step (w : ℕ) (hw : 10 ≤ w) (κZ : ℕ) (x a b zi zj xi xj : AE) (s u : MachineState F)
    (hag : IAg w s u) (hx : x.okc (PK w)) (ha : a.okc (PK w)) (hb : b.okc (PK w)) (hzi : zi.okc (PK w))
    (hzj : zj.okc (PK w)) (hxi : xi.okc (PK w)) (hxj : xj.okc (PK w)) (hne : κZ ≠ x.ev s.indices 0) :
    ∃ t, Runs n inp (mcopy (WS w) (Kl w κZ) (I w x) (I w a) (I w b) (I w zi) (I w zj) (I w xi) (I w xj)) u t ∧
      (∀ p q, mat t κZ p q =
        if zi.ev s.indices 0 ≤ p ∧ p < zi.ev s.indices 0 + a.ev s.indices 0 ∧
           zj.ev s.indices 0 ≤ q ∧ q < zj.ev s.indices 0 + b.ev s.indices 0
        then mat u (x.ev s.indices 0) (p - zi.ev s.indices 0 + xi.ev s.indices 0) (q - zj.ev s.indices 0 + xj.ev s.indices 0)
        else mat u κZ p q) ∧
      Eff (· = κZ) (Kw (WS w)) u t ∧ IAg w s t ∧ t.cost = u.cost := by
  obtain ⟨t, ht, hv, he, hc⟩ := mcopy_spec (n := n) (inp := inp) (WS w) (Kl w κZ) (I w x) (I w a) (I w b)
    (I w zi) (I w zj) (I w xi) (I w xj) u (by simp)
    (AE.stabL (pk_kw w) (kj_kw w) [.lit κZ, x, a, b, zi, zj, xi, xj] (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨trivial, AE.okc_ok _ hx, AE.okc_ok _ ha, AE.okc_ok _ hb, AE.okc_ok _ hzi, AE.okc_ok _ hzj,
        AE.okc_ok _ hxi, AE.okc_ok _ hxj⟩))
    (by rw [eval_Kl, ev_I hag hx]; exact hne)
  simp only [eval_Kl, ev_I hag hx, ev_I hag ha, ev_I hag hb, ev_I hag hzi, ev_I hag hzj, ev_I hag hxi,
    ev_I hag hxj] at hv he
  exact ⟨t, ht, hv, he, hag.trans (iag_kw hw he), hc⟩

theorem powLoop_spec (w : ℕ) (u : MachineState F) (H : ℕ) (hH : arr u (KH w) 0 = H)
    (h0 : arr u (KPOW w) 0 = 1) :
    ∃ t, Runs n inp (powLoop w) u t ∧ (∀ i ≤ H, arr t (KPOW w) i = 2 ^ i) ∧
      Eff (fun _ => False) (fun κ => κ = KPOW w ∨ κ = KJ w) u t ∧ t.cost = u.cost := by
  let Inv : ℕ → MachineState F → Prop := fun k v =>
    (∀ i ≤ k, arr v (KPOW w) i = 2 ^ i) ∧ Eff (fun _ => False) (fun κ => κ = KPOW w ∨ κ = KJ w) u v ∧
      v.cost = u.cost
  have hlen : (I w (eHH w)).eval n u.indices = H := by
    rw [eval_I_s]; simp only [eHH, AE.ev_rd, AE.ev_lit]; exact hH
  have hKJ : KJ w ≠ KPOW w := by simp
  obtain ⟨t, ht, hI⟩ := for1_gen (n := n) (inp := inp) (KJ w) (I w (eHH w))
    (sI w (KPOW w) (.add .cv (.lit 1)) (.mul (.lit 2) (.rd (KPOW w) .cv))) u Inv
    (by
      intro k v x y ⟨h1, h2, h3⟩
      refine ⟨fun i hi => ?_, (h2.trans (Eff.setArr v _ x y (by simp [KCTR]))).mono (fun _ h => h.elim id id)
        (fun κ h => h.elim id (fun h => Or.inr h)), by simpa using h3⟩
      simp only [arr_setArr]; rw [if_neg (fun h => hKJ h.1.symm)]; exact h1 i hi)
    ⟨fun i hi => by rw [Nat.le_zero.mp hi]; exact h0, (Eff.refl u).mono (fun _ h => h) (fun _ h => h.elim),
      rfl⟩
    (by
      intro k _ v ⟨h1, h2, h3⟩ hv0 hv1
      refine ⟨_, runs_setI' (KJ w) (KPOW w) _ _ v, ⟨fun i hi => ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [arr_setArr, AE.ev_add, AE.ev_cv, AE.ev_lit, AE.ev_mul, AE.ev_rd, hv0]
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with hi | rfl
        · rw [if_neg (by omega)]; exact h1 i (by omega)
        · rw [if_pos (by simp), h1 k le_rfl, pow_succ, mul_comm]
      · exact (h2.trans (Eff.setArr v _ _ _ (by simp [KCTR]))).mono (fun _ h => h.elim id id)
          (fun κ h => h.elim id (fun h => Or.inl h))
      · simpa using h3
      · simp only [arr_setArr]; rw [if_neg (fun h => hKJ h.1)]; exact hv0
      · simp only [arr_setArr]; rw [if_neg (fun h => hKJ h.1)]; exact hv1)
  rw [hlen] at hI
  exact ⟨t, ht, hI.1, hI.2.1, hI.2.2⟩

theorem setupA_spec (w : ℕ) (hw : 10 ≤ w) (κA h c : IndexExpr) (s : MachineState F)
    (hs : ∀ e ∈ [κA, h, c], Stab (fun κ => w ≤ κ) n s.indices e) :
    ∃ t, Runs n inp (setupA w κA h c) s t ∧ arr t (KH w) 0 = h.eval n s.indices ∧
      arr t (KC0 w) 0 = c.eval n s.indices ∧ arr t (KAK w) 0 = κA.eval n s.indices ∧
      Eff (fun _ => False) (fun κ => w ≤ κ) s t ∧ t.cost = s.cost := by
  have r1 := runs_setI (n := n) (inp := inp) (Kl w (KH w)) (Kl w 0) h s
  simp only [eval_Kl] at r1
  have a1 : AgreeI (fun κ => w ≤ κ) (setArr s (KH w) 0 (h.eval n s.indices)).indices s.indices :=
    agreeI_setArr s _ 0 _ _ (by simp)
  have r2 := runs_setI (n := n) (inp := inp) (Kl w (KC0 w)) (Kl w 0) c (setArr s (KH w) 0 (h.eval n s.indices))
  simp only [eval_Kl] at r2
  rw [MAC.stab_eq (hs c (by simp)) a1] at r2
  have a2 : AgreeI (fun κ => w ≤ κ) (setArr (setArr s (KH w) 0 (h.eval n s.indices)) (KC0 w) 0
      (c.eval n s.indices)).indices s.indices :=
    (agreeI_setArr _ _ 0 _ _ (by simp)).trans a1 (fun _ h => h)
  have r3 := runs_setI (n := n) (inp := inp) (Kl w (KAK w)) (Kl w 0) κA
    (setArr (setArr s (KH w) 0 (h.eval n s.indices)) (KC0 w) 0 (c.eval n s.indices))
  simp only [eval_Kl] at r3
  rw [MAC.stab_eq (hs κA (by simp)) a2] at r3
  refine ⟨_, Runs.seq r1 (Runs.seq r2 r3), by simp, by simp, by simp, ?_, by simp⟩
  exact ((Eff.setArr s _ 0 _ (by simp only [KCTR, KH, KC0, KAK]; omega)).trans ((Eff.setArr _ _ 0 _ (by simp only [KCTR, KH, KC0, KAK]; omega)).trans
    (Eff.setArr _ _ 0 _ (by simp only [KCTR, KH, KC0, KAK]; omega)))).mono (fun _ h => by simp_all)
    (fun κ h => by
      rcases h with h | h | h
      · rw [h]; simp
      · rw [h]; simp only [KC0]; omega
      · rw [h]; simp only [KAK]; omega)

theorem arr_sa {F : Type*} [Zero F] (v : MachineState F) (κ i x κ' i' : ℕ) (h : κ' ≠ κ) :
    arr (setArr v κ i x) κ' i' = arr v κ' i' := by
  simp only [arr_setArr]; rw [if_neg (fun h' => h h'.1)]

theorem setupB_spec (w sf : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf) (u : MachineState F) (H C0 vA : ℕ)
    (hH : arr u (KH w) 0 = H) (hC0 : arr u (KC0 w) 0 = C0) (hA : arr u (KAK w) 0 = vA) (hvA : vA < sf)
    (hfr : Fresh u) :
    ∃ t, Runs n inp (setupB w sf) u t ∧ Pre w H C0 (2 ^ H + C0 + 1) H t ∧ arr t (KC w) H = C0 ∧
      arr t (KSIDE w) H = 0 ∧
      (∀ i < 2 ^ H, ∀ j < C0, InM sf (2 ^ H + C0 + 1) t H i j = mat u vA i j) ∧
      Eff (· = FIN sf) (fun κ => w ≤ κ) u t ∧ t.cost = u.cost := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = 2 ^ H + C0 + 1 := ⟨_, rfl⟩
  rw [← hBdef]

  have q4 := runs_setI' (n := n) (inp := inp) (KJ w) (KPOW w) (.lit 0) (.lit 1) u
  simp only [AE.ev_lit] at q4
  obtain ⟨u4, hu4⟩ : ∃ v, v = setArr u (KPOW w) 0 1 := ⟨_, rfl⟩
  rw [← hu4] at q4

  obtain ⟨u5, q5, hp5, e5, c5⟩ := powLoop_spec (n := n) (inp := inp) w u4 H
    (by rw [hu4, arr_sa _ _ _ _ _ _ (by simp)]; exact hH) (by rw [hu4]; simp)
  have f5 : ∀ κ, κ ≠ KPOW w → κ ≠ KJ w → ∀ i, arr u5 κ i = arr u κ i := fun κ h1 h2 i => by
    rw [e5.frI κ (fun h => h.elim h1 h2) i, hu4, arr_sa _ _ _ _ _ _ h1]

  have q6 := runs_setI' (n := n) (inp := inp) (KJ w) (KBIG w) (.lit 0)
    (.add (.add (.rd (KPOW w) (eHH w)) (.rd (KC0 w) (.lit 0))) (.lit 1)) u5
  have v6 : (AE.add (.add (.rd (KPOW w) (eHH w)) (.rd (KC0 w) (.lit 0))) (.lit 1)).ev u5.indices
      (arr u5 (KJ w) 0) = B := by
    simp only [eHH, AE.ev_add, AE.ev_rd, AE.ev_lit]
    rw [f5 (KH w) (by simp) (by simp), hH, hp5 H le_rfl, f5 (KC0 w) (by simp) (by simp), hC0, hBdef]
  rw [v6, AE.ev_lit] at q6
  obtain ⟨u6, hu6⟩ : ∃ v, v = setArr u5 (KBIG w) 0 B := ⟨_, rfl⟩
  rw [← hu6] at q6
  have g6 : ∀ κ, κ ≠ KPOW w → κ ≠ KJ w → κ ≠ KBIG w → ∀ i, arr u6 κ i = arr u κ i := fun κ h1 h2 h3 i => by
    rw [hu6, arr_sa _ _ _ _ _ _ h3, f5 κ h1 h2]

  have vA6 : (AE.rd (KAK w) (.lit 0)).ev u6.indices 0 = vA := by
    simp only [AE.ev_rd, AE.ev_lit]; rw [g6 _ (by simp) (by simp) (by simp), hA]
  have vP6 : (AE.rd (KPOW w) (eHH w)).ev u6.indices 0 = 2 ^ H := by
    simp only [eHH, AE.ev_rd, AE.ev_lit]
    rw [g6 (KH w) (by simp) (by simp) (by simp), hH, hu6, arr_sa _ _ _ _ _ _ (by simp), hp5 H le_rfl]
  have vC6 : (AE.rd (KC0 w) (.lit 0)).ev u6.indices 0 = C0 := by
    simp only [AE.ev_rd, AE.ev_lit]; rw [g6 _ (by simp) (by simp) (by simp), hC0]
  have vHB6 : (AE.mul (eHH w) (.rd (KBIG w) (.lit 0))).ev u6.indices 0 = H * B := by
    simp only [eHH, AE.ev_mul, AE.ev_rd, AE.ev_lit]
    rw [g6 (KH w) (by simp) (by simp) (by simp), hH, hu6]; simp
  obtain ⟨u7, q7, hv7, e7, -, c7⟩ := mcopyX_step (n := n) (inp := inp) w hw (FIN sf) (.rd (KAK w) (.lit 0))
    (.rd (KPOW w) (eHH w)) (.rd (KC0 w) (.lit 0)) (.mul (eHH w) (.rd (KBIG w) (.lit 0))) (.lit 0) (.lit 0)
    (.lit 0) u6 u6 (IAg.refl w u6) (by simp [AE.okc, PK]) (by simp [AE.okc, eHH, PK])
    (by simp [AE.okc, PK]) (by simp [AE.okc, eHH, PK]) trivial trivial trivial
    (by rw [vA6]; simp only [FIN]; omega)
  simp only [vA6, vP6, vC6, vHB6, AE.ev_lit] at hv7
  have h7 : ∀ κ, ¬ Kw (WS w) κ → ∀ i, arr u7 κ i = arr u6 κ i := fun κ h i => e7.frI κ h i
  have kH7 : arr u7 (KH w) 0 = H := by
    rw [h7 _ (by simp [Kw]), g6 _ (by simp) (by simp) (by simp), hH]
  have kC7 : arr u7 (KC0 w) 0 = C0 := by
    rw [h7 _ (by simp [Kw]), g6 _ (by simp) (by simp) (by simp), hC0]

  have q8 := runs_setI' (n := n) (inp := inp) (KJ w) (KC w) (eHH w) (.rd (KC0 w) (.lit 0)) u7
  simp only [eHH, AE.ev_rd, AE.ev_lit, kH7, kC7] at q8
  have q9 := runs_setI' (n := n) (inp := inp) (KJ w) (KPH w) (eHH w) (.lit 0) (setArr u7 (KC w) H C0)
  simp only [eHH, AE.ev_rd, AE.ev_lit] at q9
  rw [arr_sa _ _ _ _ _ _ (by simp), kH7] at q9
  have q10 := runs_setI' (n := n) (inp := inp) (KJ w) (KSIDE w) (eHH w) (.lit 0)
    (setArr (setArr u7 (KC w) H C0) (KPH w) H 0)
  simp only [eHH, AE.ev_rd, AE.ev_lit] at q10
  rw [arr_sa _ _ _ _ _ _ (by simp), arr_sa _ _ _ _ _ _ (by simp), kH7] at q10
  have q11 := runs_setI' (n := n) (inp := inp) (KJ w) (KLV w) (.lit 0) (eHH w)
    (setArr (setArr (setArr u7 (KC w) H C0) (KPH w) H 0) (KSIDE w) H 0)
  simp only [eHH, AE.ev_rd, AE.ev_lit] at q11
  rw [arr_sa _ _ _ _ _ _ (by simp), arr_sa _ _ _ _ _ _ (by simp), arr_sa _ _ _ _ _ _ (by simp), kH7] at q11
  obtain ⟨t, ht⟩ : ∃ v, v = setArr (setArr (setArr (setArr u7 (KC w) H C0) (KPH w) H 0) (KSIDE w) H 0)
    (KLV w) 0 H := ⟨_, rfl⟩
  rw [← ht] at q11
  have hrun : Runs n inp (setupB w sf) u t :=
    Runs.seq q4 (Runs.seq q5 (Runs.seq q6 (Runs.seq q7 (Runs.seq q8 (Runs.seq q9 (Runs.seq q10 q11))))))
  have t7 : ∀ κ i, κ ≠ KC w → κ ≠ KPH w → κ ≠ KSIDE w → κ ≠ KLV w → arr t κ i = arr u7 κ i := by
    intro κ i h1 h2 h3 h4
    rw [ht, arr_sa _ _ _ _ _ _ h4, arr_sa _ _ _ _ _ _ h3, arr_sa _ _ _ _ _ _ h2, arr_sa _ _ _ _ _ _ h1]
  have tm : ∀ κ i j, mat t κ i j = mat u7 κ i j := by intro κ i j; rw [ht]; simp
  have E : Eff (· = FIN sf) (fun κ => w ≤ κ) u t := by
    have tr : ∀ {a b c : MachineState F}, Eff (· = FIN sf) (fun κ => w ≤ κ) a b →
        Eff (· = FIN sf) (fun κ => w ≤ κ) b c → Eff (· = FIN sf) (fun κ => w ≤ κ) a c := fun h1 h2 =>
      (h1.trans h2).mono (fun _ h => h.elim id id) (fun _ h => h.elim id id)
    have sa : ∀ (a : MachineState F) κ i x, w ≤ κ → κ ≠ KCTR → Eff (· = FIN sf) (fun κ => w ≤ κ) a (setArr a κ i x) :=
      fun a κ i x h1 h2 => (Eff.setArr a κ i x h2).mono (fun _ h => h.elim) (fun _ h => by rw [h]; exact h1)
    have e7' : Eff (· = FIN sf) (fun κ => w ≤ κ) u6 u7 := e7.mono (fun _ h => h)
      (fun κ h => by simp only [Kw, WS] at h; omega)
    have e5' : Eff (· = FIN sf) (fun κ => w ≤ κ) u4 u5 := e5.mono (fun _ h => h.elim)
      (fun κ h => by rcases h with h | h <;> (rw [h]; simp))
    have s4 : Eff (· = FIN sf) (fun κ => w ≤ κ) u u4 := by
      rw [hu4]; exact sa u _ 0 1 (by simp) (by simp [KCTR])
    have s6 : Eff (· = FIN sf) (fun κ => w ≤ κ) u5 u6 := by
      rw [hu6]; exact sa u5 _ 0 B (by simp) (by simp [KCTR])
    have s8 : Eff (· = FIN sf) (fun κ => w ≤ κ) u7 t := by
      rw [ht]
      exact tr (sa _ _ _ _ (by simp) (by simp [KCTR])) (tr (sa _ _ _ _ (by simp) (by simp [KCTR]))
        (tr (sa _ _ _ _ (by simp) (by simp [KCTR])) (sa _ _ _ _ (by simp) (by simp [KCTR]; omega))))
    exact tr s4 (tr e5' (tr s6 (tr e7' s8)))
  refine ⟨t, hrun, ⟨⟨?_, ?_, fun i hi => ?_⟩, by rw [ht]; simp, by rw [ht]; simp, le_rfl, by rw [ht]; simp,
    by rw [ht]; simp, E.fresh hfr⟩, by rw [ht]; simp, by rw [ht]; simp, fun i hi j hj => ?_, E, ?_⟩
  · rw [t7 _ _ (by simp) (by simp) (by simp) (by simp), kH7]
  · rw [t7 _ _ (by simp) (by simp) (by simp) (by simp), h7 _ (by simp [Kw]), hu6]; simp
  · rw [t7 _ _ (by simp) (by simp) (by simp) (by simp), h7 _ (by simp [Kw]), hu6, arr_sa _ _ _ _ _ _ (by simp),
      hp5 i hi]
  · simp only [InM]
    rw [tm, hv7, if_pos ⟨by omega, by omega, by omega, by omega⟩]
    have : H * B + i - H * B + 0 = i := by omega
    rw [this]; simp only [Nat.sub_zero, Nat.add_zero]
    rw [hu6, mat_setArr, e5.frF _ id, hu4, mat_setArr]
  · rw [ht]; simp only [setArr_cost]; rw [c7, hu6, setArr_cost, c5, hu4, setArr_cost]

theorem outP_spec (w sf kr krows kcols kinv kdet : ℕ) (hw : 10 ≤ w) (hsf : 10 ≤ sf)
    (hk1 : 10 ≤ kr ∧ kr < w) (hk2 : 10 ≤ krows ∧ krows < w) (hk3 : 10 ≤ kcols ∧ kcols < w)
    (hkinv : kinv < sf) (hkdet : kdet < sf) (hkd : kinv ≠ kdet)
    (hkd' : kr ≠ krows ∧ kr ≠ kcols ∧ krows ≠ kcols)
    (t : MachineState F) (H B r : ℕ) (hH : arr t (KH w) 0 = H) (hB : arr t (KBIG w) 0 = B)
    (hr : arr t (KR w) (2 * H) = r) :
    ∃ tf, Runs n inp (outP w sf kr krows kcols kinv kdet) t tf ∧ arr tf kr 0 = r ∧
      (∀ a < r, arr tf krows a = arr t (KROWS w) (2 * H * B + a)) ∧
      (∀ a < r, arr tf kcols a = arr t (KCOLS w) (2 * H * B + a)) ∧
      (∀ a < r, ∀ b < r, mat tf kinv a b = mat t (FINV sf) (2 * H * B + a) b) ∧
      mat tf kdet 0 0 = mat t (FDET sf) (2 * H) 0 ∧
      Eff (fun κ => κ = kinv ∨ κ = kdet) (fun κ => κ = kr ∨ κ = krows ∨ κ = kcols ∨ w ≤ κ) t tf ∧
      tf.cost = t.cost := by
  let G : MachineState F → Prop := fun v => ∀ κ i, w ≤ κ → κ ≠ KJ w → arr v κ i = arr t κ i
  have vRT : ∀ v, G v → ∀ j, (eRT w).ev v.indices j = r := by
    intro v hv j; simp only [eRT, eT2, eHH, AE.ev_rd, AE.ev_lit, AE.ev_mul]
    rw [hv (KH w) 0 (by simp) (by simp), hH, hv (KR w) _ (by simp) (by simp), hr]
  have vTB : ∀ v, G v → ∀ j, (eTB w).ev v.indices j = 2 * H * B := by
    intro v hv j; simp only [eTB, eT2, eHH, AE.ev_rd, AE.ev_lit, AE.ev_mul]
    rw [hv (KH w) 0 (by simp) (by simp), hH, hv (KBIG w) 0 (by simp) (by simp), hB]
  have G0 : G t := fun _ _ _ _ => rfl

  have q13 := runs_setI' (n := n) (inp := inp) (KJ w) kr (.lit 0) (eRT w) t
  rw [vRT t G0, AE.ev_lit] at q13
  have G13 : G (setArr t kr 0 r) := fun κ i h1 _ => arr_sa _ _ _ _ _ _ (by omega)

  obtain ⟨u14, q14, m14, -, e14, c14⟩ := gl (n := n) (inp := inp) w krows (eRT w) .cv
    (.rd (KROWS w) (.add (eTB w) .cv)) (setArr t kr 0 r)
    (fun κ => κ = KR w ∨ κ = KH w ∨ κ = KROWS w ∨ κ = KBIG w)
    (by intro κ h; simp only [KR, KH, KROWS, KBIG, KJ] at h ⊢; omega)
    trivial (by simp [AE.ok, eTB, eT2, eHH]) (by simp; omega) (by simp only [KCTR]; omega) (by simp [KCTR])
    r (by rw [eval_I_s]; exact vRT _ G13 _) (fun j => j) (fun j => arr t (KROWS w) (2 * H * B + j))
    (fun j _ => by simp) (fun j _ => by
      simp only [AE.ev_rd, AE.ev_add, AE.ev_cv]; rw [vTB _ G13, G13 _ _ (by simp) (by simp)])
    (fun j _ j' _ h => h)
  have G14 : G u14 := fun κ i h1 h2 => by
    rw [e14.frI κ (fun h => by rcases h with h | h <;> omega) i]; exact G13 κ i h1 h2

  obtain ⟨u15, q15, m15, -, e15, c15⟩ := gl (n := n) (inp := inp) w kcols (eRT w) .cv
    (.rd (KCOLS w) (.add (eTB w) .cv)) u14
    (fun κ => κ = KR w ∨ κ = KH w ∨ κ = KCOLS w ∨ κ = KBIG w)
    (by intro κ h; simp only [KR, KH, KCOLS, KBIG, KJ] at h ⊢; omega)
    trivial (by simp [AE.ok, eTB, eT2, eHH]) (by simp; omega) (by simp only [KCTR]; omega) (by simp [KCTR])
    r (by rw [eval_I_s]; exact vRT _ G14 _) (fun j => j) (fun j => arr t (KCOLS w) (2 * H * B + j))
    (fun j _ => by simp) (fun j _ => by
      simp only [AE.ev_rd, AE.ev_add, AE.ev_cv]; rw [vTB _ G14, G14 _ _ (by simp) (by simp)])
    (fun j _ j' _ h => h)
  have G15 : G u15 := fun κ i h1 h2 => by
    rw [e15.frI κ (fun h => by rcases h with h | h <;> omega) i]; exact G14 κ i h1 h2

  obtain ⟨u16, q16, hv16, e16, -, c16⟩ := mcopy_step (n := n) (inp := inp) w hw kinv (FINV sf) (eRT w) (eRT w)
    (.lit 0) (.lit 0) (eTB w) (.lit 0) u15 u15 (IAg.refl w u15) (by simp [AE.okc, eRT, eT2, eHH, PK])
    (by simp [AE.okc, eRT, eT2, eHH, PK]) trivial trivial (by simp [AE.okc, eTB, eT2, eHH, PK]) trivial
    (by simp only [FINV]; omega)
  simp only [vRT _ G15, vTB _ G15, AE.ev_lit] at hv16

  have kH16 : arr u16 (KH w) 0 = H := by
    rw [e16.frI _ (by simp [Kw]), G15 _ _ (by simp) (by simp), hH]
  have q17 := runs_copy (n := n) (inp := inp) (Kl w kdet) (Kl w 0) (Kl w 0) (Kl w (FDET sf)) (I w (eT2 w))
    (Kl w 0) u16
  simp only [eval_Kl] at q17
  rw [eval_I_s] at q17
  simp only [eT2, eHH, AE.ev_mul, AE.ev_rd, AE.ev_lit, kH16] at q17
  have hm15 : ∀ κ i j, mat u15 κ i j = mat t κ i j := fun κ i j => by
    rw [e15.frF κ id, e14.frF κ id, mat_setArr]
  refine ⟨_, Runs.seq q13 (Runs.seq q14 (Runs.seq q15 (Runs.seq q16 q17))), ?_, fun a ha => ?_, fun a ha => ?_,
    fun a ha b hb => ?_, ?_, ?_, ?_⟩
  · rw [arr_setMat, e16.frI _ (by simp only [Kw, WS]; omega), e15.frI _ (fun h => by obtain ⟨d1, d2, d3⟩ := hkd'; rcases h with h | h <;> (try simp only [KJ] at h) <;> omega),
      e14.frI _ (fun h => by obtain ⟨d1, d2, d3⟩ := hkd'; rcases h with h | h <;> (try simp only [KJ] at h) <;> omega)]
    simp
  · rw [arr_setMat, e16.frI _ (by simp only [Kw, WS]; omega), e15.frI _ (fun h => by obtain ⟨d1, d2, d3⟩ := hkd'; rcases h with h | h <;> (try simp only [KJ] at h) <;> omega),
      m14 a ha]
  · rw [arr_setMat, e16.frI _ (by simp only [Kw, WS]; omega), m15 a ha]
  · rw [mat_setMat, if_neg (fun h => hkd h.1), hv16, if_pos ⟨by omega, by omega, by omega, by omega⟩, hm15]
    congr 1 <;> omega
  · rw [mat_setMat, if_pos ⟨rfl, rfl, rfl⟩, e16.frF _ (by simp only [FDET]; omega), hm15]
  · exact ((((Eff.setArr t kr 0 r (by simp only [KCTR]; omega)).trans e14).trans e15).trans
      (e16.trans (Eff.setMat _ _ _ _ _))).mono
      (fun κ h => by
        rcases h with ((h | h) | h) | h | h
        · exact h.elim
        · exact h.elim
        · exact h.elim
        · exact Or.inl h
        · exact Or.inr h)
      (fun κ h => by
        rcases h with ((h | h | h) | h | h) | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rw [h]; right; right; right; simp
        · exact Or.inr (Or.inr (Or.inl h))
        · rw [h]; right; right; right; simp
        · right; right; right; simp only [Kw, WS] at h; omega
        · exact h.elim)
  · simp only [setMat_cost]; rw [c16, c15, c14, setArr_cost]

theorem top_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf : ℕ) (κA h c : IndexExpr) (kr krows kcols kinv kdet : ℕ)
    (s : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf)
    (hs : ∀ e ∈ [κA, h, c], Stab (fun κ => w ≤ κ) n s.indices e)
    (hkI : ∀ k ∈ [kr, krows, kcols], 10 ≤ k ∧ k < w)
    (hkF : ∀ k ∈ [kinv, kdet, κA.eval n s.indices], 10 ≤ k ∧ k < sf)
    (hkd : kinv ≠ kdet ∧ kinv ≠ κA.eval n s.indices ∧ kdet ≠ κA.eval n s.indices)
    (hkd' : kr ≠ krows ∧ kr ≠ kcols ∧ krows ≠ kcols) (hfresh : Fresh s)
    (K : ℝ) (hK3 : 3 ≤ K) (hK : 2 * K + (6 * max (rmK Cₘ nₘ) 0 + 5) ≤ K * (2 : ℝ) ^ (ω - 1)) :
    ∃ t, Runs n inp (topProg M nₘ w sf κA h c kr krows kcols kinv kdet) s t ∧
      RMValid (mat s (κA.eval n s.indices)) (2 ^ h.eval n s.indices) (c.eval n s.indices)
        ⟨arr t kr 0, arr t krows, arr t kcols, mat t kinv, mat t kdet 0 0⟩ ∧
      Eff (fun κ => κ = kinv ∨ κ = kdet ∨ sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF)
        (fun κ => κ = kr ∨ κ = krows ∨ κ = kcols ∨ w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) s t ∧
      (t.cost : ℝ) ≤ s.cost + K * ((2 ^ h.eval n s.indices : ℕ) : ℝ) ^ (ω - 1) *
        ((max (2 ^ h.eval n s.indices) (c.eval n s.indices) : ℕ) : ℝ) := by
  obtain ⟨H, hHd⟩ : ∃ H, H = h.eval n s.indices := ⟨_, rfl⟩
  obtain ⟨C0, hCd⟩ : ∃ C0, C0 = c.eval n s.indices := ⟨_, rfl⟩
  obtain ⟨vA, hAd⟩ : ∃ vA, vA = κA.eval n s.indices := ⟨_, rfl⟩
  rw [← hHd, ← hCd, ← hAd]
  rw [← hAd] at hkF hkd
  have hk1 := hkI kr (by simp)
  have hk2 := hkI krows (by simp)
  have hk3 := hkI kcols (by simp)
  have hki := hkF kinv (by simp)
  have hkt := hkF kdet (by simp)
  have hka := hkF vA (by simp)

  obtain ⟨s1, ra, hH1, hC1, hA1, ea, ca⟩ := setupA_spec (n := n) (inp := inp) w hw κA h c s hs
  rw [← hHd] at hH1; rw [← hCd] at hC1; rw [← hAd] at hA1
  obtain ⟨s2, rb, hpre, hKC2, hS2, hIn2, eb, cb⟩ :=
    setupB_spec (n := n) (inp := inp) w sf hw hsf s1 H C0 vA hH1 hC1 hA1 hka.2 (ea.fresh hfresh)
  obtain ⟨B, hBd⟩ : ∃ B, B = 2 ^ H + C0 + 1 := ⟨_, rfl⟩
  rw [← hBd] at hpre hIn2

  obtain ⟨t3, St, hlv3, hv3, W3, c3⟩ := node_spec (n := n) (inp := inp) M hM hω hω3 w sf H C0 B hw hsf hBd K hK3 hK
    H s2 hpre
  rw [hKC2, hS2, Nat.add_zero] at hv3
  rw [hS2] at W3
  have hctx3 : Ctx w H B t3 := Ctx.of_win hw hpre.ctx W3
  have rl : Runs n inp (mainLoop M nₘ w sf) s2 t3 := St.loop (Runs.loop_stop (cond_eq hlv3 hctx3.hH))

  obtain ⟨tf, ro, hr, hrows, hcols, hinv, hdet, eo, co⟩ := outP_spec (n := n) (inp := inp) w sf kr krows kcols
    kinv kdet hw hsf hk1 hk2 hk3 hki.2 hkt.2 hkd.1 hkd' t3 H B _ hctx3.hH hctx3.hB rfl
  refine ⟨tf, Runs.seq ra (Runs.seq rb (Runs.seq rl ro)), ?_, ?_, ?_⟩
  · refine RMValid.congr hv3 (fun i hi j hj => ?_) hr hrows hcols hinv hdet
    rw [hIn2 i hi j hj, ea.frF _ id]
  · have e3 := W3.to_eff (KF := fun κ => sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF) (KI := fun κ => w ≤ κ ∨ κ = KCTR ∨
        κ = KDIM ∨ κ = KOCT)
      (fun κ i j hA => by
        unfold AF at hA
        rcases hA with h | h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · left; omega
        · right; left; exact h
        · right; right; exact h
        all_goals (left; rw [h]; simp))
      (fun κ i hA => by
        unfold AI at hA
        rcases hA with h | h | h | h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩ | ⟨h, -⟩
        · left; omega
        · right; left; exact h
        · right; right; left; exact h
        · right; right; right; exact h
        all_goals (left; rw [h]; simp))
    refine (((ea.trans eb).trans e3).trans eo).mono (fun κ hκ => ?_) (fun κ hκ => ?_)
    · rcases hκ with ((h | h) | h | h | h) | h | h
      · exact h.elim
      · right; right; left; rw [h]; simp
      · right; right; left; exact h
      · right; right; right; left; exact h
      · right; right; right; right; exact h
      · left; exact h
      · right; left; exact h
    · rcases hκ with ((h | h) | h | h | h | h) | h | h | h | h
      · right; right; right; left; exact h
      · right; right; right; left; exact h
      · right; right; right; left; exact h
      · right; right; right; right; left; exact h
      · right; right; right; right; right; left; exact h
      · right; right; right; right; right; right; exact h
      · left; exact h
      · right; left; exact h
      · right; right; left; exact h
      · right; right; right; left; exact h
  · rw [co]
    have : (s2.cost : ℝ) = s.cost := by rw [cb, ca]
    linarith

end

end RK
end OPS
end

section
set_option autoImplicit false
open Finset
namespace OPS
open OddPermSum.Evaluation

noncomputable def rkK (ω Cₘ : ℝ) (nₘ : ℕ) : ℝ :=
  3 + (6 * max (rmK Cₘ nₘ) 0 + 5) / ((2 : ℝ) ^ (ω - 1) - 2)

theorem RK.rkK_facts {ω Cₘ : ℝ} {nₘ : ℕ} (hω : 2 < ω) :
    3 ≤ rkK ω Cₘ nₘ ∧ 2 * rkK ω Cₘ nₘ + (6 * max (rmK Cₘ nₘ) 0 + 5) ≤ rkK ω Cₘ nₘ * (2 : ℝ) ^ (ω - 1) := by
  have h2 : (2 : ℝ) ^ (1 : ℝ) < (2 : ℝ) ^ (ω - 1) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_one] at h2
  have hD : 0 < (2 : ℝ) ^ (ω - 1) - 2 := by linarith
  have hN : 0 < 6 * max (rmK Cₘ nₘ) 0 + 5 := by have := le_max_right (rmK Cₘ nₘ) 0; linarith
  have hq : 0 ≤ (6 * max (rmK Cₘ nₘ) 0 + 5) / ((2 : ℝ) ^ (ω - 1) - 2) := div_nonneg hN.le hD.le
  have hKD : rkK ω Cₘ nₘ * ((2 : ℝ) ^ (ω - 1) - 2) =
      3 * ((2 : ℝ) ^ (ω - 1) - 2) + (6 * max (rmK Cₘ nₘ) 0 + 5) := by
    unfold rkK; field_simp
  refine ⟨by unfold rkK; linarith, ?_⟩
  nlinarith

section
variable {F : Type*} [Field F] [DecidableEq F]

noncomputable def rankMinor (M : AlgebraicProgram F) (nₘ : ℕ) (w sf : ℕ) (κA h c : IndexExpr)
    (kr krows kcols kinv kdet : ℕ) : AlgebraicProgram F :=
  RK.topProg M nₘ w sf κA h c kr krows kcols kinv kdet

theorem rankMinor_spec (M : AlgebraicProgram F) {ω Cₘ : ℝ} {nₘ : ℕ}
    (hM : MultipliesWithin M ω Cₘ nₘ) (hω : 2 < ω) (hω3 : ω ≤ 3)
    (w sf : ℕ) (κA h c : IndexExpr) (kr krows kcols kinv kdet : ℕ) {n : ℕ} {inp : List F}
    (s : MachineState F) (hw : 10 ≤ w) (hsf : 10 ≤ sf)
    (hs : ∀ e ∈ [κA, h, c], Stab (fun κ => w ≤ κ) n s.indices e)
    (hkI : ∀ k ∈ [kr, krows, kcols], 10 ≤ k ∧ k < w)
    (hkF : ∀ k ∈ [kinv, kdet, κA.eval n s.indices], 10 ≤ k ∧ k < sf)
    (hkd : kinv ≠ kdet ∧ kinv ≠ κA.eval n s.indices ∧ kdet ≠ κA.eval n s.indices)
    (hkd' : kr ≠ krows ∧ kr ≠ kcols ∧ krows ≠ kcols)
    (hfresh : Fresh s) :
    ∃ t, Runs n inp (rankMinor M nₘ w sf κA h c kr krows kcols kinv kdet) s t ∧
      RMValid (mat s (κA.eval n s.indices)) (2 ^ h.eval n s.indices) (c.eval n s.indices)
        ⟨arr t kr 0, arr t krows, arr t kcols, mat t kinv, mat t kdet 0 0⟩ ∧
      Eff (fun κ => κ = kinv ∨ κ = kdet ∨ sf ≤ κ ∨ κ = KBUF ∨ κ = KOBUF)
        (fun κ => κ = kr ∨ κ = krows ∨ κ = kcols ∨ w ≤ κ ∨ κ = KCTR ∨ κ = KDIM ∨ κ = KOCT) s t ∧
      (t.cost : ℝ) ≤ s.cost + rkK ω Cₘ nₘ * ((2 ^ h.eval n s.indices : ℕ) : ℝ) ^ (ω - 1) *
        ((max (2 ^ h.eval n s.indices) (c.eval n s.indices) : ℕ) : ℝ) :=
  RK.top_spec M hM hω hω3 w sf κA h c kr krows kcols kinv kdet s hw hsf hs hkI hkF hkd hkd' hfresh
    (rkK ω Cₘ nₘ) (RK.rkK_facts hω).1 (RK.rkK_facts hω).2

theorem rkK_pos {ω Cₘ : ℝ} {nₘ : ℕ} (hω : 2 < ω) (hC : 0 < Cₘ) : 0 < rkK ω Cₘ nₘ := by
  have := (RK.rkK_facts (Cₘ := Cₘ) (nₘ := nₘ) hω).1; linarith

end
end OPS
end


