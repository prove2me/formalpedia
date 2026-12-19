-- Prove2me | solution 1 for ProperEqExtensive.Sec5.clf_gate_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:41.118571+00:00
-- url     : https://prove2.me/submissions/16bf2550-6ea2-4788-840a-6b3cb6e34d3f

import Mathlib
import Definitions.hex_ff.hex_2d.Def_ProperEqExtensive_PPADRed_Circ
import Theorems.hex_24.hex_9d.Thm_ProperEqExtensive_CLF_fixed_point_solves


namespace ProperEqExtensive.PPADRed

open ProperEqExtensive

def gv (inp : ℕ → ℝ) (gs : List Gate) : List ℝ :=
  gs.foldl (fun vals g => vals ++ [g.eval inp vals]) []

def vv (inp : ℕ → ℝ) (gs : List Gate) (i : ℕ) : ℝ := (gv inp gs).getD i 0

def GoodG (N : ℕ) (gs : List Gate) (i : ℕ) (g : Gate) : Prop :=
  (∀ k, g = .input k → k < N) ∧ (∀ a ∈ g.args, a < i) ∧
    ∀ a b, g = .mul a b → (∃ q, gs[a]? = some (.const q)) ∨ (∃ q, gs[b]? = some (.const q))

def Good (N : ℕ) (gs : List Gate) : Prop := ∀ i (h : i < gs.length), GoodG N gs i gs[i]

def SpecP {β : Type} (N : ℕ) (gs0 : List Gate) (b : Bld β) (Q : β → List Gate → Prop) : Prop :=
  ∀ gs, gs0 <+: gs → Good N gs → gs <+: (b gs).2 ∧ Good N (b gs).2 ∧ Q (b gs).1 (b gs).2

def Slot (inp : ℕ → ℝ) (S : ℝ) (s : ℕ) (gs : List Gate) : Prop := s < gs.length ∧ vv inp gs s = S

def Stable {β : Type} (Q : β → List Gate → Prop) : Prop :=
  ∀ x gs gs', gs <+: gs' → Q x gs → Q x gs'

theorem k1_foldl_prefix (inp : ℕ → ℝ) (l : List Gate) (acc : List ℝ) :
    ∃ r, l.foldl (fun vals g => vals ++ [g.eval inp vals]) acc = acc ++ r := by
  induction l generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons g l ih =>
    obtain ⟨r, hr⟩ := ih (acc ++ [g.eval inp acc])
    exact ⟨[g.eval inp acc] ++ r, by simp [List.foldl_cons, hr]⟩

theorem k1_gv_len (inp : ℕ → ℝ) (gs : List Gate) : (gv inp gs).length = gs.length := by
  unfold gv
  suffices ∀ acc : List ℝ, (gs.foldl (fun vals g => vals ++ [g.eval inp vals]) acc).length =
      acc.length + gs.length by simpa using this []
  induction gs with
  | nil => simp
  | cons g l ih => intro acc; simp [List.foldl_cons, ih]; omega

theorem k1_gv_snoc (inp : ℕ → ℝ) (gs : List Gate) (g : Gate) :
    gv inp (gs ++ [g]) = gv inp gs ++ [g.eval inp (gv inp gs)] := by
  unfold gv; simp [List.foldl_append]

theorem k1_gv_prefix (inp : ℕ → ℝ) {gs gs' : List Gate} (h : gs <+: gs') :
    gv inp gs <+: gv inp gs' := by
  obtain ⟨l, rfl⟩ := h
  unfold gv
  rw [List.foldl_append]
  obtain ⟨r, hr⟩ := k1_foldl_prefix inp l (List.foldl (fun vals g => vals ++ [g.eval inp vals]) [] gs)
  rw [hr]; exact List.prefix_append _ _

theorem k1_vv_prefix (inp : ℕ → ℝ) {gs gs' : List Gate} (h : gs <+: gs') {i : ℕ}
    (hi : i < gs.length) : vv inp gs' i = vv inp gs i := by
  obtain ⟨r, hr⟩ := k1_gv_prefix inp h
  unfold vv
  rw [← hr]
  have : i < (gv inp gs).length := by rw [k1_gv_len]; exact hi
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ this]
  simp [List.getElem_append_left this]

theorem k1_slot_stable (inp : ℕ → ℝ) (S : ℝ) : Stable (fun s gs => Slot inp S s gs) := by
  intro s gs gs' h ⟨h1, h2⟩
  refine ⟨lt_of_lt_of_le h1 h.length_le, ?_⟩
  rw [k1_vv_prefix inp h h1, h2]

theorem k1_getElem?_prefix {gs gs' : List Gate} (h : gs <+: gs') {a : ℕ} (ha : a < gs.length) :
    gs'[a]? = gs[a]? := by
  obtain ⟨l, rfl⟩ := h
  rw [List.getElem?_append_left ha]

theorem k1_good_snoc {N : ℕ} {gs : List Gate} {g : Gate} (hg : Good N gs)
    (hG : GoodG N gs gs.length g) : Good N (gs ++ [g]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  have hpre : gs <+: gs ++ [g] := List.prefix_append _ _
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · rw [List.getElem_append_left hi]
    obtain ⟨h1, h2, h3⟩ := hg i hi
    refine ⟨h1, h2, fun a b hab => ?_⟩
    have hargs : a < i ∧ b < i := by
      have := h2; rw [hab] at this; simp [Gate.args] at this; exact this
    rcases h3 a b hab with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl ⟨q, by rw [k1_getElem?_prefix hpre (by omega)]; exact hq⟩
    · exact Or.inr ⟨q, by rw [k1_getElem?_prefix hpre (by omega)]; exact hq⟩
  · subst hi
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    obtain ⟨h1, h2, h3⟩ := hG
    refine ⟨h1, h2, fun a b hab => ?_⟩
    have hargs : a < gs.length ∧ b < gs.length := by
      have := h2; rw [hab] at this; simp [Gate.args] at this; exact this
    rcases h3 a b hab with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl ⟨q, by rw [k1_getElem?_prefix hpre hargs.1]; exact hq⟩
    · exact Or.inr ⟨q, by rw [k1_getElem?_prefix hpre hargs.2]; exact hq⟩

theorem k1_emit_core (inp : ℕ → ℝ) {N : ℕ} {gs : List Gate} {g : Gate} (hg : Good N gs)
    (hG : GoodG N gs gs.length g) :
    gs <+: (emit g gs).2 ∧ Good N (emit g gs).2 ∧ (emit g gs).1 < (emit g gs).2.length ∧
      vv inp (emit g gs).2 (emit g gs).1 = g.eval inp (gv inp gs) := by
  refine ⟨List.prefix_append _ _, k1_good_snoc hg hG, by simp [emit], ?_⟩
  simp only [emit, vv, k1_gv_snoc]
  rw [List.getD_eq_getElem _ _ (by simp [k1_gv_len])]
  simp [List.getElem_append_right, k1_gv_len]

theorem k1_emit_const (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) (q : ℚ) :
    SpecP N gs0 (emit (.const q)) (Slot inp (q : ℝ)) := by
  intro gs _ hg
  obtain ⟨h1, h2, h3, h4⟩ := k1_emit_core inp (g := .const q) hg
    ⟨by simp, by simp [Gate.args], by simp⟩
  exact ⟨h1, h2, h3, by rw [h4]; rfl⟩

theorem k1_emit_input (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) (k : ℕ) (hk : k < N) :
    SpecP N gs0 (emit (.input k)) (Slot inp (inp k)) := by
  intro gs _ hg
  obtain ⟨h1, h2, h3, h4⟩ := k1_emit_core inp (g := .input k) hg
    ⟨by intro k' h; cases h; exact hk, by simp [Gate.args], by simp⟩
  exact ⟨h1, h2, h3, by rw [h4]; rfl⟩

theorem k1_vv_of_slot (inp : ℕ → ℝ) {gs0 gs : List Gate} (h : gs0 <+: gs) {S : ℝ} {a : ℕ}
    (ha : Slot inp S a gs0) : (gv inp gs).getD a 0 = S := (k1_slot_stable inp S a gs0 gs h ha).2

theorem k1_emit_bin (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) (mk : ℕ → ℕ → Gate)
    (op : ℝ → ℝ → ℝ) (hmk : ∀ a b, (mk a b).args = [a, b]) (hin : ∀ a b k, mk a b ≠ .input k)
    (hmul : ∀ a b c d, mk a b ≠ .mul c d)
    (hev : ∀ a b (vals : List ℝ), (mk a b).eval inp vals = op (vals.getD a 0) (vals.getD b 0))
    {a b : ℕ} {va vb : ℝ} (ha : Slot inp va a gs0) (hb : Slot inp vb b gs0) :
    SpecP N gs0 (emit (mk a b)) (Slot inp (op va vb)) := by
  intro gs hpre hg
  have hl := hpre.length_le
  obtain ⟨h1, h2, h3, h4⟩ := k1_emit_core inp (g := mk a b) hg
    ⟨fun k h => absurd h (hin a b k), by have := ha.1; have := hb.1; rw [hmk]; simp; omega,
     fun c d h => absurd h (hmul a b c d)⟩
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4, hev, k1_vv_of_slot inp hpre ha, k1_vv_of_slot inp hpre hb]

theorem k1_emit_add (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) {a b : ℕ} {va vb : ℝ}
    (ha : Slot inp va a gs0) (hb : Slot inp vb b gs0) :
    SpecP N gs0 (emit (.add a b)) (Slot inp (va + vb)) :=
  k1_emit_bin inp N gs0 Gate.add (· + ·) (fun _ _ => rfl) (fun _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ => rfl) ha hb

theorem k1_emit_sub (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) {a b : ℕ} {va vb : ℝ}
    (ha : Slot inp va a gs0) (hb : Slot inp vb b gs0) :
    SpecP N gs0 (emit (.sub a b)) (Slot inp (va - vb)) :=
  k1_emit_bin inp N gs0 Gate.sub (· - ·) (fun _ _ => rfl) (fun _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ => rfl) ha hb

theorem k1_emit_max (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) {a b : ℕ} {va vb : ℝ}
    (ha : Slot inp va a gs0) (hb : Slot inp vb b gs0) :
    SpecP N gs0 (emit (.max a b)) (Slot inp (max va vb)) :=
  k1_emit_bin inp N gs0 Gate.max (fun x y => max x y) (fun _ _ => rfl) (fun _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ => rfl) ha hb

theorem k1_emit_min (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) {a b : ℕ} {va vb : ℝ}
    (ha : Slot inp va a gs0) (hb : Slot inp vb b gs0) :
    SpecP N gs0 (emit (.min a b)) (Slot inp (min va vb)) :=
  k1_emit_bin inp N gs0 Gate.min (fun x y => min x y) (fun _ _ => rfl) (fun _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ => rfl) ha hb

theorem k1_mulc (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) (q : ℚ) {a : ℕ} {va : ℝ}
    (ha : Slot inp va a gs0) : SpecP N gs0 (mulc q a) (Slot inp ((q : ℝ) * va)) := by
  intro gs hpre hg
  obtain ⟨h1, h2, h3, h4⟩ := k1_emit_const inp N gs0 q gs hpre hg
  set r := emit (.const q) gs with hr
  have hc : r.1 = gs.length := rfl
  have hpre2 : gs0 <+: r.2 := hpre.trans h1
  have hl := hpre2.length_le
  have hcq : r.2[r.1]? = some (.const q) := by simp [hr, emit]
  have hG : GoodG N r.2 r.2.length (.mul r.1 a) := by
    refine ⟨fun k h => (by cases h), ?_, fun c d h => ?_⟩
    · have := ha.1
      simp only [Gate.args, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> omega
    · cases h; exact Or.inl ⟨q, hcq⟩
  obtain ⟨g1, g2, g3, g4⟩ := k1_emit_core inp h2 hG
  refine ⟨h1.trans g1, g2, g3, ?_⟩
  show vv inp (emit (.mul r.1 a) r.2).2 (emit (.mul r.1 a) r.2).1 = _
  rw [g4]
  show (gv inp r.2).getD r.1 0 * (gv inp r.2).getD a 0 = _
  rw [show (gv inp r.2).getD r.1 0 = (q : ℝ) from h4, k1_vv_of_slot inp hpre2 ha]

theorem k1_lin {γ : Type} (inp : ℕ → ℝ) (N : ℕ) (g : γ → ℚ × ℕ) (w : γ → ℝ) (l : List γ) :
    ∀ (gs0 : List Gate) (base : ℕ) (vb : ℝ), Slot inp vb base gs0 →
      (∀ x ∈ l, Slot inp (w x) (g x).2 gs0) →
      SpecP N gs0 (lin base (l.map g)) (Slot inp (vb + (l.map (fun x => ((g x).1 : ℝ) * w x)).sum)) := by
  induction l with
  | nil =>
    intro gs0 base vb hb _ gs hpre hg
    refine ⟨List.prefix_refl _, hg, ?_⟩
    simpa [lin] using k1_slot_stable inp vb base gs0 gs hpre hb
  | cons x l ih =>
    intro gs0 base vb hb ht gs hpre hg
    have hb' := k1_slot_stable inp vb base gs0 gs hpre hb
    obtain ⟨h1, h2, h3⟩ := k1_mulc inp N gs ((g x).1)
      (k1_slot_stable inp _ _ gs0 gs hpre (ht x (by simp))) gs (List.prefix_refl _) hg
    set r1 := mulc (g x).1 (g x).2 gs
    obtain ⟨g1, g2, g3⟩ := k1_emit_add inp N r1.2 (k1_slot_stable inp vb base gs r1.2 h1 hb') h3
      r1.2 (List.prefix_refl _) h2
    set r2 := emit (.add base r1.1) r1.2
    have hpre2 : gs0 <+: r2.2 := (hpre.trans h1).trans g1
    obtain ⟨k1, k2, k3⟩ := ih r2.2 r2.1 _ g3
      (fun t' ht' => k1_slot_stable inp _ _ gs0 r2.2 hpre2 (ht t' (by simp [ht'])))
      r2.2 (List.prefix_refl _) g2
    refine ⟨(h1.trans g1).trans k1, k2, ?_⟩
    show Slot inp _ (lin r2.1 (l.map g) r2.2).1 (lin r2.1 (l.map g) r2.2).2
    have e : vb + ((x :: l).map (fun x => ((g x).1 : ℝ) * w x)).sum =
        vb + ((g x).1 : ℝ) * w x + (l.map (fun x => ((g x).1 : ℝ) * w x)).sum := by simp; ring
    rw [e]; exact k3

theorem k1_fmax {γ : Type} (inp : ℕ → ℝ) (N : ℕ) (g : γ → ℕ) (w : γ → ℝ) (l : List γ) :
    ∀ (gs0 : List Gate) (acc : ℕ) (va : ℝ), Slot inp va acc gs0 →
      (∀ x ∈ l, Slot inp (w x) (g x) gs0) →
      SpecP N gs0 (fmax acc (l.map g)) (Slot inp ((l.map w).foldl max va)) := by
  induction l with
  | nil =>
    intro gs0 acc va ha _ gs hpre hg
    refine ⟨List.prefix_refl _, hg, ?_⟩
    simpa [fmax] using k1_slot_stable inp va acc gs0 gs hpre ha
  | cons x l ih =>
    intro gs0 acc va ha hs gs hpre hg
    obtain ⟨h1, h2, h3⟩ := k1_emit_max inp N gs (k1_slot_stable inp va acc gs0 gs hpre ha)
      (k1_slot_stable inp _ _ gs0 gs hpre (hs x (by simp))) gs (List.prefix_refl _) hg
    set r := emit (.max acc (g x)) gs
    have hpre2 : gs0 <+: r.2 := hpre.trans h1
    obtain ⟨k1, k2, k3⟩ := ih r.2 r.1 _ h3
      (fun s' hs' => k1_slot_stable inp _ _ gs0 r.2 hpre2 (hs s' (by simp [hs'])))
      r.2 (List.prefix_refl _) h2
    exact ⟨h1.trans k1, k2, by simpa [fmax] using k3⟩

theorem k1_mapB {α β : Type} [DecidableEq α] [Inhabited β] (N : ℕ) (f : α → Bld β)
    (Q : α → β → List Gate → Prop) (hQ : ∀ a, Stable (Q a)) (l : List α) :
    ∀ gs0, (∀ a ∈ l, SpecP N gs0 (f a) (Q a)) →
      SpecP N gs0 (mapB f l) (fun F gs => ∀ a ∈ l, Q a (F a) gs) := by
  induction l with
  | nil => intro gs0 _ gs _ hg; exact ⟨List.prefix_refl _, hg, by simp⟩
  | cons a l ih =>
    intro gs0 hf gs hpre hg
    obtain ⟨h1, h2, h3⟩ := hf a (by simp) gs hpre hg
    set r1 := f a gs
    obtain ⟨k1, k2, k3⟩ := ih gs0 (fun b hb => hf b (by simp [hb])) r1.2 (hpre.trans h1) h2
    refine ⟨h1.trans k1, k2, ?_⟩
    intro b hb
    show Q b (if b = a then r1.1 else (mapB f l r1.2).1 b) (mapB f l r1.2).2
    by_cases hba : b = a
    · subst hba; rw [if_pos rfl]; exact hQ b _ _ _ k1 h3
    · rw [if_neg hba]
      exact k3 b (by simpa [hba] using hb)

theorem k1_mapB_stable {α β : Type} (Q : α → β → List Gate → Prop) (hQ : ∀ a, Stable (Q a))
    (l : List α) : Stable (fun (F : α → β) gs => ∀ a ∈ l, Q a (F a) gs) :=
  fun _ _ _ h hF a ha => hQ a _ _ _ h (hF a ha)

theorem k1_spec_mono {β : Type} {N : ℕ} {gs0 : List Gate} {b : Bld β} {Q Q' : β → List Gate → Prop}
    (h : SpecP N gs0 b Q) (hQ : ∀ x gs, Q x gs → Q' x gs) : SpecP N gs0 b Q' :=
  fun gs hpre hg => let ⟨a, b, c⟩ := h gs hpre hg; ⟨a, b, hQ _ _ c⟩

theorem k1_spec_pre {β : Type} {N : ℕ} {gs0 gs1 : List Gate} {b : Bld β} {Q : β → List Gate → Prop}
    (h : SpecP N gs0 b Q) (hp : gs0 <+: gs1) : SpecP N gs1 b Q :=
  fun gs hpre hg => h gs (hp.trans hpre) hg
theorem k1_bind {β γ : Type} {N : ℕ} {gs0 : List Gate} {b1 : Bld β} {b2 : β → Bld γ}
    {Q1 : β → List Gate → Prop} {Q2 : γ → List Gate → Prop}
    (h1 : SpecP N gs0 b1 Q1) (h2 : ∀ v gs1, gs0 <+: gs1 → Q1 v gs1 → SpecP N gs1 (b2 v) Q2) :
    SpecP N gs0 (bnd b1 b2) Q2 := by
  intro gs hpre hg
  obtain ⟨a1, a2, a3⟩ := h1 gs hpre hg
  obtain ⟨c1, c2, c3⟩ := h2 _ _ (hpre.trans a1) a3 _ (List.prefix_refl _) a2
  exact ⟨a1.trans c1, c2, c3⟩

theorem k1_ret {β : Type} {N : ℕ} {gs0 : List Gate} (v : β) (Q : β → List Gate → Prop)
    (h : ∀ gs, gs0 <+: gs → Q v gs) : SpecP N gs0 (fun gs => (v, gs)) Q :=
  fun gs hpre hg => ⟨List.prefix_refl _, hg, h gs hpre⟩

variable (Γ : EFG) (inp : ℕ → ℝ) (N : ℕ)

end ProperEqExtensive.PPADRed

noncomputable section

namespace ProperEqExtensive.Sec5

open ProperEqExtensive ProperEqExtensive.PPADRed

/-- The CLF-gate circuit builder: inputs `b` (positions `0..m-1`), `h` (`m..2m-1`), `α`
(`2m..2m+n-1`); returns the gates of `x = −R + 2Rα` and of `α' = clamp₀¹(α − Σᵢ wᵢ aᵢ/(2R))`. -/
def clfB (m n : ℕ) (A : Fin m → Fin n → ℚ) (R : ℚ) : Bld ((Fin n → ℕ) × (Fin n → ℕ)) :=
  bnd (emit (.const 0)) fun Z =>
  bnd (emit (.const 1)) fun O =>
  bnd (emit (.const (-R))) fun NR =>
  bnd (mapB (fun i : Fin m => emit (.input i)) (List.finRange m)) fun B =>
  bnd (mapB (fun i : Fin m => emit (.input (m + i))) (List.finRange m)) fun H =>
  bnd (mapB (fun l : Fin n => emit (.input (2 * m + l))) (List.finRange n)) fun AL =>
  bnd (mapB (fun l : Fin n => lin NR ([l].map fun l' => (2 * R, AL l'))) (List.finRange n)) fun X =>
  bnd (mapB (fun i : Fin m =>
      bnd (mulc (-1) (B i)) fun nb =>
      bnd (lin nb ((List.finRange n).map fun l => (A i l, X l))) fun s =>
      bnd (emit (.max (H i) Z)) fun hp =>
      bnd (emit (.max s Z)) fun sp =>
      emit (.min hp sp)) (List.finRange m)) fun W =>
  bnd (mapB (fun l : Fin n =>
      bnd (lin (AL l) ((List.finRange m).map fun i => (-(A i l) / (2 * R), W i))) fun st =>
      bnd (emit (.max st Z)) fun c1 =>
      emit (.min c1 O)) (List.finRange n)) fun AO =>
  fun gs => ((X, AO), gs)

/-- The CLF-gate circuit: outputs `x` then `α'`. -/
def clfC (m n : ℕ) (A : Fin m → Fin n → ℚ) (R : ℚ) : Circuit :=
  ⟨2 * m + n, (clfB m n A R []).2,
    (List.finRange n).map (clfB m n A R []).1.1 ++ (List.finRange n).map (clfB m n A R []).1.2⟩

section vals
variable (m n : ℕ) (A : Fin m → Fin n → ℚ) (R : ℚ) (inp : ℕ → ℝ)

def xv (l : Fin n) : ℝ :=
  ((-R : ℚ) : ℝ) + ([l].map fun l' => (((2 * R, (0 : ℕ)) : ℚ × ℕ).1 : ℝ) * inp (2 * m + l')).sum

def wv (i : Fin m) : ℝ :=
  min (max (inp (m + i)) ((0 : ℚ) : ℝ))
    (max (((-1 : ℚ) : ℝ) * inp i +
      ((List.finRange n).map fun l => (((A i l, (0 : ℕ)) : ℚ × ℕ).1 : ℝ) * xv m n R inp l).sum)
      ((0 : ℚ) : ℝ))

def aov (l : Fin n) : ℝ :=
  min (max (inp (2 * m + l) + ((List.finRange m).map fun i =>
      (((-(A i l) / (2 * R), (0 : ℕ)) : ℚ × ℕ).1 : ℝ) * wv m n A R inp i).sum) ((0 : ℚ) : ℝ))
    ((1 : ℚ) : ℝ)
end vals

theorem clfB_spec (m n : ℕ) (A : Fin m → Fin n → ℚ) (R : ℚ) (inp : ℕ → ℝ) :
    SpecP (2 * m + n) [] (clfB m n A R) (fun p gs => ∀ l : Fin n,
      Slot inp (xv m n R inp l) (p.1 l) gs ∧ Slot inp (aov m n A R inp l) (p.2 l) gs) := by
  have st := k1_slot_stable inp
  unfold clfB
  refine k1_bind (k1_emit_const inp _ [] 0) (fun Z gs1 _ hZ => ?_)
  refine k1_bind (k1_emit_const inp _ gs1 1) (fun O gs2 h12 hO => ?_)
  refine k1_bind (k1_emit_const inp _ gs2 (-R)) (fun NR gs3 h23 hNR => ?_)
  refine k1_bind (k1_mapB _ _ (fun (i : Fin m) b gs => Slot inp (inp i) b gs)
    (fun _ => k1_slot_stable inp _) _ gs3
    (fun i _ => k1_emit_input inp _ gs3 i (by omega))) (fun B gs4 h34 hB => ?_)
  refine k1_bind (k1_mapB _ _ (fun (i : Fin m) b gs => Slot inp (inp (m + i)) b gs)
    (fun _ => k1_slot_stable inp _) _ gs4
    (fun i _ => k1_emit_input inp _ gs4 (m + i) (by omega))) (fun H gs5 h45 hH => ?_)
  refine k1_bind (k1_mapB _ _ (fun (l : Fin n) b gs => Slot inp (inp (2 * m + l)) b gs)
    (fun _ => k1_slot_stable inp _) _ gs5
    (fun l _ => k1_emit_input inp _ gs5 (2 * m + l) (by omega))) (fun AL gs6 h56 hAL => ?_)
  have h36 := (h34.trans h45).trans h56
  refine k1_bind (k1_mapB _ _ (fun (l : Fin n) b gs => Slot inp (xv m n R inp l) b gs)
    (fun _ => k1_slot_stable inp _) _ gs6
    (fun l _ => k1_lin inp _ (fun l' : Fin n => ((2 * R : ℚ), AL l')) (fun l' => inp (2 * m + l'))
      [l] gs6 NR _ (st _ _ _ _ h36 hNR)
      (fun l' _ => hAL l' (List.mem_finRange _)))) (fun X gs7 h67 hX => ?_)
  have h17 := (((h12.trans h23).trans h36).trans h67)
  have h47 := (h45.trans h56).trans h67
  refine k1_bind (k1_mapB _ _ (fun (i : Fin m) b gs => Slot inp (wv m n A R inp i) b gs)
    (fun _ => k1_slot_stable inp _) _ gs7 (fun i _ => ?_)) (fun W gs8 h78 hW => ?_)
  · refine k1_bind (k1_mulc inp _ gs7 (-1) (st _ _ _ _ h47 (hB i (List.mem_finRange _))))
      (fun nb gsA hpA hnb => ?_)
    refine k1_bind (k1_lin inp _ (fun l : Fin n => (A i l, X l)) (xv m n R inp) (List.finRange n)
      gsA nb _ hnb (fun l _ => st _ _ _ _ hpA (hX l (List.mem_finRange _))))
      (fun s gsB hpB hs => ?_)
    have h7B := hpA.trans hpB
    refine k1_bind (k1_emit_max inp _ gsB
      (st _ _ _ _ ((h56.trans h67).trans h7B) (hH i (List.mem_finRange _)))
      (st _ _ _ _ (h17.trans h7B) hZ)) (fun hp gsC hpC hhp => ?_)
    refine k1_bind (k1_emit_max inp _ gsC (st _ _ _ _ hpC hs)
      (st _ _ _ _ ((h17.trans h7B).trans hpC) hZ)) (fun sp gsD hpD hsp => ?_)
    exact k1_emit_min inp _ gsD (st _ _ _ _ hpD hhp) hsp
  · refine k1_bind (k1_mapB _ _ (fun (l : Fin n) b gs => Slot inp (aov m n A R inp l) b gs)
      (fun _ => k1_slot_stable inp _) _ gs8 (fun l _ => ?_)) (fun AO gs9 h89 hAO => ?_)
    · refine k1_bind (k1_lin inp _ (fun i : Fin m => (-(A i l) / (2 * R), W i)) (wv m n A R inp)
        (List.finRange m) gs8 (AL l) _ (st _ _ _ _ (h67.trans h78) (hAL l (List.mem_finRange _)))
        (fun i _ => hW i (List.mem_finRange _))) (fun s gsB hpB hs => ?_)
      refine k1_bind (k1_emit_max inp _ gsB hs
        (st _ _ _ _ ((h17.trans h78).trans hpB) hZ)) (fun c1 gsC hpC hc1 => ?_)
      exact k1_emit_min inp _ gsC hc1
        (st _ _ _ _ ((((h23.trans h36).trans h67).trans h78).trans (hpB.trans hpC)) hO)
    · exact k1_ret _ _ (fun gs hp l =>
        ⟨st _ _ _ _ ((h78.trans h89).trans hp) (hX l (List.mem_finRange _)),
         st _ _ _ _ hp (hAO l (List.mem_finRange _))⟩)


def Adds {β : Type} (b : Bld β) (c : ℕ) : Prop := ∀ gs, (b gs).2.length = gs.length + c

theorem adds_of_eq {β : Type} {b : Bld β} {c c' : ℕ} (h : Adds b c) (e : c = c') : Adds b c' :=
  e ▸ h

theorem adds_emit (g : Gate) : Adds (emit g) 1 := fun gs => by simp [emit]

theorem adds_bnd {β γ : Type} {b1 : Bld β} {b2 : β → Bld γ} {c1 c2 : ℕ} (h1 : Adds b1 c1)
    (h2 : ∀ v, Adds (b2 v) c2) : Adds (bnd b1 b2) (c1 + c2) := fun gs => by
  simp only [bnd]; rw [h2, h1]; ring

theorem adds_mulc (q : ℚ) (a : ℕ) : Adds (mulc q a) 2 := fun gs => by simp [mulc, emit]

theorem adds_lin (base : ℕ) (l : List (ℚ × ℕ)) : Adds (lin base l) (3 * l.length) := by
  induction l generalizing base with
  | nil => intro gs; simp [lin]
  | cons t l ih =>
    intro gs
    simp only [lin]
    rw [ih]; simp [mulc, emit]; ring

theorem adds_mapB {α β : Type} [DecidableEq α] [Inhabited β] {f : α → Bld β} {c : ℕ}
    (hf : ∀ a, Adds (f a) c) (l : List α) : Adds (mapB f l) (c * l.length) := by
  induction l with
  | nil => intro gs; simp [mapB]
  | cons a l ih =>
    intro gs
    simp only [mapB]
    rw [ih, hf]; simp; ring

theorem adds_ret {β : Type} (v : β) : Adds (fun gs => (v, gs)) 0 := fun gs => rfl

theorem rowW_len (m n : ℕ) (A : Fin m → Fin n → ℚ) (B H : Fin m → ℕ) (X : Fin n → ℕ) (Z : ℕ)
    (i : Fin m) :
    Adds (bnd (mulc (-1) (B i)) fun nb =>
      bnd (lin nb ((List.finRange n).map fun l => (A i l, X l))) fun s =>
      bnd (emit (.max (H i) Z)) fun hp =>
      bnd (emit (.max s Z)) fun sp =>
      emit (.min hp sp)) (3 * n + 5) := by
  have := adds_bnd (adds_mulc (-1) (B i)) fun nb =>
    adds_bnd (adds_lin nb ((List.finRange n).map fun l => (A i l, X l))) fun s =>
    adds_bnd (adds_emit (.max (H i) Z)) fun hp =>
    adds_bnd (adds_emit (.max s Z)) fun sp => adds_emit (.min hp sp)
  refine adds_of_eq this ?_
  simp only [List.length_map, List.length_finRange]; ring

theorem rowO_len (m n : ℕ) (A : Fin m → Fin n → ℚ) (R : ℚ) (AL : Fin n → ℕ) (W : Fin m → ℕ)
    (Z O : ℕ) (l : Fin n) :
    Adds (bnd (lin (AL l) ((List.finRange m).map fun i => (-(A i l) / (2 * R), W i))) fun st =>
      bnd (emit (.max st Z)) fun c1 =>
      emit (.min c1 O)) (3 * m + 2) := by
  have := adds_bnd (adds_lin (AL l) ((List.finRange m).map fun i => (-(A i l) / (2 * R), W i)))
    fun st => adds_bnd (adds_emit (.max st Z)) fun c1 => adds_emit (.min c1 O)
  refine adds_of_eq this ?_
  simp only [List.length_map, List.length_finRange]

theorem rowX_len (n : ℕ) (R : ℚ) (NR : ℕ) (AL : Fin n → ℕ) (l : Fin n) :
    Adds (lin NR ([l].map fun l' => (2 * R, AL l'))) 3 :=
  adds_of_eq (adds_lin _ _) (by simp only [List.length_map, List.length_singleton])

theorem clfB_len (m n : ℕ) (A : Fin m → Fin n → ℚ) (R : ℚ) :
    Adds (clfB m n A R) (3 + 7 * m + 6 * n + 6 * m * n) := by
  have := adds_bnd (adds_emit (.const 0)) fun Z => adds_bnd (adds_emit (.const 1)) fun O =>
    adds_bnd (adds_emit (.const (-R))) fun NR =>
    adds_bnd (adds_mapB (fun i : Fin m => adds_emit (.input i)) (List.finRange m)) fun B =>
    adds_bnd (adds_mapB (fun i : Fin m => adds_emit (.input (m + i))) (List.finRange m)) fun H =>
    adds_bnd (adds_mapB (fun l : Fin n => adds_emit (.input (2 * m + l))) (List.finRange n))
      fun AL =>
    adds_bnd (adds_mapB (rowX_len n R NR AL) (List.finRange n)) fun X =>
    adds_bnd (adds_mapB (rowW_len m n A B H X Z) (List.finRange m)) fun W =>
    adds_bnd (adds_mapB (rowO_len m n A R AL W Z O) (List.finRange n)) fun AO =>
      adds_ret (β := (Fin n → ℕ) × (Fin n → ℕ)) (X, AO)
  refine adds_of_eq this ?_
  simp only [List.length_finRange]; ring

theorem clamp_scale (R t : ℝ) (hR : 0 < R) :
    max (-R) (min R (-R + 2 * R * t)) = -R + 2 * R * min (max t 0) 1 := by
  rcases le_total t 0 with h0 | h0
  · rw [max_eq_right h0, min_eq_left (by norm_num : (0:ℝ) ≤ 1),
      min_eq_right (by nlinarith), max_eq_left (by nlinarith)]; ring
  · rw [max_eq_left h0]
    rcases le_total t 1 with h1 | h1
    · rw [min_eq_left h1, min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
    · rw [min_eq_right h1, min_eq_left (by nlinarith), max_eq_right (by linarith)]; ring

theorem hsumF (k : ℕ) (f : Fin k → ℝ) : ((List.finRange k).map f).sum = ∑ x, f x :=
  (Fin.sum_univ_def f).symm

theorem clf_gate_circuit' (m n : ℕ) (A : Fin m → Fin n → ℚ) (R : ℚ) (hR : 0 < R) :
    ∃ C : Circuit, C.HasShape (2 * m + n) (n + n) ∧ C.IsPL ∧
      C.gates.length ≤ 7 * (m + 1) * (n + 1) ∧
      ∀ inp : ℕ → ℝ,
        (∀ l : Fin n, C.outVal inp (n + l) ∈ Set.Icc (0 : ℝ) 1) ∧
        ((∃ y : Fin n → ℝ, (∀ l, |y l| ≤ R) ∧
            ∀ i : Fin m, 0 < inp (m + i) → ∑ l, (A i l : ℝ) * y l ≤ inp i) →
          (∀ l : Fin n, C.outVal inp (n + l) = inp (2 * m + l)) →
          (∀ l : Fin n, |C.outVal inp l| ≤ R) ∧
            ∀ i : Fin m, 0 < inp (m + i) → ∑ l, (A i l : ℝ) * C.outVal inp l ≤ inp i) := by
  have hspec := fun inp => clfB_spec m n A R inp [] (List.prefix_refl _)
    (fun i h => absurd h (by simp))
  obtain ⟨-, hgood, hsl0⟩ := hspec (fun _ => 0)
  have hout1 : ∀ inp (l : Fin n), (clfC m n A R).outVal inp l = xv m n R inp l := by
    intro inp l
    have := ((hspec inp).2.2 l).1.2
    have e : (List.map (clfB m n A R []).1.1 (List.finRange n) ++
        List.map (clfB m n A R []).1.2 (List.finRange n)).getD (l : ℕ) 0 = (clfB m n A R []).1.1 l := by
      rw [List.getD_append _ _ _ _ (by simp)]; simp [List.getD_eq_getElem?_getD]
    show (gv inp (clfB m n A R []).2).getD ((List.map (clfB m n A R []).1.1 (List.finRange n) ++
        List.map (clfB m n A R []).1.2 (List.finRange n)).getD (l : ℕ) 0) 0 = _
    rw [e]; exact this
  have hout2 : ∀ inp (l : Fin n), (clfC m n A R).outVal inp (n + l) = aov m n A R inp l := by
    intro inp l
    have := ((hspec inp).2.2 l).2.2
    have e : (List.map (clfB m n A R []).1.1 (List.finRange n) ++
        List.map (clfB m n A R []).1.2 (List.finRange n)).getD (n + l) 0 = (clfB m n A R []).1.2 l := by
      rw [List.getD_append_right _ _ _ _ (by simp)]; simp [List.getD_eq_getElem?_getD]
    show (gv inp (clfB m n A R []).2).getD ((List.map (clfB m n A R []).1.1 (List.finRange n) ++
        List.map (clfB m n A R []).1.2 (List.finRange n)).getD (n + l) 0) 0 = _
    rw [e]; exact this
  refine ⟨clfC m n A R, ⟨⟨fun i hi => ⟨(hgood i hi).1, (hgood i hi).2.1⟩, ?_⟩, rfl, by simp [clfC]⟩,
    fun i hi a b hab => (hgood i hi).2.2 a b hab, ?_, fun inp => ?_⟩
  · intro o ho
    simp only [clfC, List.mem_append, List.mem_map] at ho
    rcases ho with ⟨l, -, rfl⟩ | ⟨l, -, rfl⟩
    · exact (hsl0 l).1.1
    · exact (hsl0 l).2.1
  · have := clfB_len m n A R []
    simp only [List.length_nil, zero_add] at this
    show (clfB m n A R []).2.length ≤ _
    rw [this]; nlinarith [Nat.zero_le (m * n)]
  refine ⟨fun l => ?_, fun hfeas hfix => ?_⟩
  · rw [hout2]
    unfold aov
    refine ⟨le_min ((by norm_num : (0:ℝ) ≤ ((0:ℚ):ℝ)).trans (le_max_right _ _)) (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set x : Fin n → ℝ := fun l => xv m n R inp l with hxdef
  have hx : ∀ l, x l = -R + 2 * R * inp (2 * m + l) := fun l => by simp [x, xv]
  have hw : ∀ i, wv m n A R inp i =
      min (max (inp (m + i)) 0) (max (∑ l, (A i l : ℝ) * x l - inp i) 0) := by
    intro i; simp only [wv, hsumF, x]; push_cast; ring_nf
  have hfx : ∀ l : Fin n, inp (2 * m + l) - (∑ i, wv m n A R inp i * (A i l : ℝ)) / (2 * R) =
      inp (2 * m + l) + ∑ i, -(A i l : ℝ) / (2 * R) * wv m n A R inp i := by
    intro l
    rw [Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have key := ProperEqExtensive.CLF.fixed_point_solves (fun i l => (A i l : ℝ)) (fun i => inp i)
    (fun i => inp (m + i)) (R : ℝ) hfeas x (fun k => ?_)
  · refine ⟨fun l => by rw [hout1]; exact key.1 l, fun i hi => ?_⟩
    simp only [hout1]; exact key.2 i hi
  · have hfk := hfix k
    rw [hout2] at hfk
    simp only [aov, hsumF] at hfk
    push_cast at hfk
    rw [← hfx k] at hfk
    simp only [← hw]
    rw [hx k, show -(R:ℝ) + 2 * R * inp (2 * m + k) - ∑ i, wv m n A R inp i * (A i k : ℝ) =
      -R + 2 * R * (inp (2 * m + k) - (∑ i, wv m n A R inp i * (A i k : ℝ)) / (2 * R)) by
        field_simp; ring, clamp_scale _ _ hRr, hfk]

end ProperEqExtensive.Sec5

open ProperEqExtensive in
theorem solution (m n : ℕ) (A : Fin m → Fin n → ℚ) (R : ℚ) (hR : 0 < R) :
    ∃ C : Circuit, C.HasShape (2 * m + n) (n + n) ∧ C.IsPL ∧
      C.gates.length ≤ 7 * (m + 1) * (n + 1) ∧
      ∀ inp : ℕ → ℝ,
        (∀ l : Fin n, C.outVal inp (n + l) ∈ Set.Icc (0 : ℝ) 1) ∧
        ((∃ y : Fin n → ℝ, (∀ l, |y l| ≤ R) ∧
            ∀ i : Fin m, 0 < inp (m + i) → ∑ l, (A i l : ℝ) * y l ≤ inp i) →
          (∀ l : Fin n, C.outVal inp (n + l) = inp (2 * m + l)) →
          (∀ l : Fin n, |C.outVal inp l| ≤ R) ∧
            ∀ i : Fin m, 0 < inp (m + i) → ∑ l, (A i l : ℝ) * C.outVal inp l ≤ inp i) :=
  ProperEqExtensive.Sec5.clf_gate_circuit' m n A R hR
