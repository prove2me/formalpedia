-- Prove2me | Definitions.hex_bc.hex_bf.Def_LinearSetReconciliation327_Main_ZR_AsmB
-- name    : LinearSetReconciliation327_Main_ZR_AsmB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:38:18.701835+00:00
-- url     : https://prove2.me/theorems/bcbf13e5-7e58-5cde-b0f0-2fc47ce44524
-- title:
--   Theorem 6.5 library chunk AsmB
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_af.hex_3b.Def_LinearSetReconciliation327_Main_ZR_AsmA

set_option maxHeartbeats 4000000

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
noncomputable section
namespace ASeed
theorem cast_perm_val {m N : ℕ} (h2 : m = N) (σ : Equiv.Perm (Fin m)) (x : Fin N) :
    ((h2 ▸ σ : Equiv.Perm (Fin N)) x).val = (σ ⟨x.val, by omega⟩).val := by
  subst h2; rfl
theorem cast_perm_symm_val {m N : ℕ} (h2 : m = N) (σ : Equiv.Perm (Fin m)) (x : Fin N) :
    ((h2 ▸ σ : Equiv.Perm (Fin N)).symm x).val = (σ.symm ⟨x.val, by omega⟩).val := by
  subst h2; rfl
theorem specPerm_val (spec : TableSpec) (r : spec.Seed) (k N : ℕ) (h : k < spec.permSizes.length)
    (h2 : spec.permSizes.get ⟨k, h⟩ = N) (x : Fin N) :
    (specPerm spec r k N x).val = (r.1 ⟨k, h⟩ ⟨x.val, by have := x.isLt; omega⟩).val := by
  unfold specPerm
  rw [dif_pos h, dif_pos h2]
  exact cast_perm_val h2 _ x
theorem specPerm_symm_val (spec : TableSpec) (r : spec.Seed) (k N : ℕ)
    (h : k < spec.permSizes.length)
    (h2 : spec.permSizes.get ⟨k, h⟩ = N) (x : Fin N) :
    ((specPerm spec r k N).symm x).val =
      ((r.1 ⟨k, h⟩).symm ⟨x.val, by have := x.isLt; omega⟩).val := by
  unfold specPerm
  rw [dif_pos h, dif_pos h2]
  exact cast_perm_symm_val h2 _ x
theorem specCoeff_eq (spec : TableSpec) (r : spec.Seed) (k a : ℕ) (h : k < spec.coeffShapes.length)
    (h' : a < (spec.coeffShapes.get ⟨k, h⟩).1) :
    specCoeff spec r k a = (r.2 ⟨k, h⟩ ⟨a, h'⟩).val := by
  unfold specCoeff
  rw [dif_pos h, dif_pos h']
def tp {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)) : Equiv.Perm (Fin b) :=
  (finCongr h).permCongr σ
theorem tp_val {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)) (x : Fin b) :
    (tp h σ x).val = (σ ⟨x.val, by omega⟩).val := by
  subst h; rfl
theorem seed_perm_congr (spec : TableSpec) (r : spec.Seed) {k k' : ℕ} (hk : k = k')
    (h : k < spec.permSizes.length) (h' : k' < spec.permSizes.length) (x : ℕ)
    (hx : x < spec.permSizes.get ⟨k, h⟩) (hx' : x < spec.permSizes.get ⟨k', h'⟩) :
    (r.1 ⟨k, h⟩ ⟨x, hx⟩).val = (r.1 ⟨k', h'⟩ ⟨x, hx'⟩).val := by
  subst hk; rfl
theorem seed_coeff_congr (spec : TableSpec) (r : spec.Seed) {k k' : ℕ} (hk : k = k')
    (h : k < spec.coeffShapes.length) (h' : k' < spec.coeffShapes.length) (x : ℕ)
    (hx : x < (spec.coeffShapes.get ⟨k, h⟩).1) (hx' : x < (spec.coeffShapes.get ⟨k', h'⟩).1) :
    (r.2 ⟨k, h⟩ ⟨x, hx⟩).val = (r.2 ⟨k', h'⟩ ⟨x, hx'⟩).val := by
  subst hk; rfl
theorem flatten_ofFn_getElem {α : Type} : ∀ (m : ℕ) (L : Fin m → List α) (s : Fin m) (k : ℕ)
    (hk : k < (L s).length) (j : ℕ)
    (_hj : j = (∑ t : Fin m, if t.val < s.val then (L t).length else 0) + k)
    (h : j < (List.ofFn L).flatten.length), (List.ofFn L).flatten[j] = (L s)[k]
  | 0, _, s, _, _, _, _, _ => s.elim0
  | m+1, L, s, k, hk, j, hj, h => by
    simp only [List.ofFn_succ, List.flatten_cons]
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s', rfl⟩
    · have hj' : j = k := by simpa using hj
      subst hj'
      rw [List.getElem_append_left hk]
    · rw [Fin.sum_univ_succ] at hj
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_lt_add_iff_right, Nat.zero_lt_succ,
        if_true] at hj
      have hle : (L 0).length ≤ j := by omega
      rw [List.getElem_append_right hle]
      exact flatten_ofFn_getElem m (fun t => L t.succ) s' k hk _ (by omega) _
theorem off_le (m : ℕ) (f : Fin m → ℕ) (s : Fin m) :
    (∑ t : Fin m, if t.val < s.val then f t else 0) + f s ≤ ∑ t, f t := by
  have e : f s = ∑ t, if t = s then f t else 0 := by simp
  rw [e, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  by_cases h1 : t.val < s.val
  · have : t ≠ s := fun h => by subst h; omega
    simp [h1, this]
  · by_cases h2 : t = s <;> simp [h1, h2]
theorem length_flatten_ofFn {α : Type} (m : ℕ) (L : Fin m → List α) :
    (List.ofFn L).flatten.length = ∑ t, (L t).length := by
  simp [List.length_flatten, List.sum_ofFn]
theorem prU_of_overwrite {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (f : α → β) (ow : β → α → α) (h1 : ∀ b a, f (ow b a) = b) (h2 : ∀ a, ow (f a) a = a)
    (h3 : ∀ b b' a, ow b (ow b' a) = ow b a) (P : β → Prop) :
    prU (fun a => P (f a)) = prU P := by
  classical
  obtain ⟨a0⟩ := ‹Nonempty α›
  have : Nonempty β := ⟨f a0⟩
  have : Nonempty {a : α // f a = f a0} := ⟨⟨a0, rfl⟩⟩
  let e : α ≃ β × {a : α // f a = f a0} :=
    { toFun := fun a => (f a, ⟨ow (f a0) a, h1 _ _⟩)
      invFun := fun p => ow p.1 p.2.1
      left_inv := fun a => by
        show ow (f a) (ow (f a0) a) = a
        rw [h3, h2]
      right_inv := fun p => by
        obtain ⟨b, a, ha⟩ := p
        refine Prod.ext (h1 _ _) (Subtype.ext ?_)
        show ow (f a0) (ow b a) = a
        rw [h3, ← ha, h2] }
  have := prU_equiv e (fun p : β × {a : α // f a = f a0} => P p.1)
  rw [prU_prod_fst] at this
  exact this
theorem prU_prod_cond {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (Q : X → Prop) (R : X → Y → Prop) (δ : ℝ) (h : ∀ x, Q x → prU (R x) ≤ δ) (hδ : 0 ≤ δ) :
    prU (fun p : X × Y => Q p.1 ∧ R p.1 p.2) ≤ δ := by
  classical
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hx : ∀ x, ((∑ y : Y, if Q x ∧ R x y then 1 else 0 : ℕ) : ℝ) ≤ δ * Fintype.card Y := by
    intro x
    by_cases hq : Q x
    · have h1 := h x hq
      rw [prU_eq_card, div_le_iff₀ hY] at h1
      have e : (∑ y : Y, if Q x ∧ R x y then 1 else 0 : ℕ) = (univ.filter (R x)).card := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun y _ => by simp [hq]
      rw [e]; exact h1
    · have e : (∑ y : Y, if Q x ∧ R x y then 1 else 0 : ℕ) = 0 := by
        exact Finset.sum_eq_zero fun y _ => by simp [hq]
      rw [e]; simp only [Nat.cast_zero]; positivity
  have hcard : (univ.filter (fun p : X × Y => Q p.1 ∧ R p.1 p.2)).card =
      ∑ x : X, ∑ y : Y, if Q x ∧ R x y then 1 else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
  have key : ((univ.filter (fun p : X × Y => Q p.1 ∧ R p.1 p.2)).card : ℝ) ≤
      δ * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) := by
    rw [hcard, Nat.cast_sum]
    calc ∑ x : X, ((∑ y : Y, if Q x ∧ R x y then 1 else 0 : ℕ) : ℝ)
        ≤ ∑ _x : X, δ * Fintype.card Y := Finset.sum_le_sum fun x _ => hx x
      _ = δ * ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]; ring
  rw [prU_eq_card, Fintype.card_prod, div_le_iff₀ (by
    rw [Nat.cast_mul]; exact mul_pos (by exact_mod_cast Fintype.card_pos) hY)]
  refine le_trans (le_of_eq ?_) key
  rw [Nat.cast_inj]
  apply congrArg
  ext p
  simp
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
theorem lenP (I : Inst2 F) :
    I.topSpec.permSizes.length = 1 + ∑ s : Fin I.P.ell, (I.cspec s).permSizes.length := by
  show (I.P.n :: (List.ofFn fun s => (I.cspec s).permSizes).flatten).length = _
  rw [List.length_cons, length_flatten_ofFn]; omega
theorem lenC (I : Inst2 F) :
    I.topSpec.coeffShapes.length = 1 + ∑ s : Fin I.P.ell, (I.cspec s).coeffShapes.length := by
  show ((I.P.d * I.P.B, 2 ^ I.P.w - 1) ::
    (List.ofFn fun s => (I.cspec s).coeffShapes).flatten).length = _
  rw [List.length_cons, length_flatten_ofFn]; omega
theorem offP_le (I : Inst2 F) (s : Fin I.P.ell) :
    I.permOff s + (I.cspec s).permSizes.length ≤ I.topSpec.permSizes.length := by
  rw [lenP]
  have := off_le I.P.ell (fun t => (I.cspec t).permSizes.length) s
  unfold Inst2.permOff; omega
theorem offC_le (I : Inst2 F) (s : Fin I.P.ell) :
    I.coeffOff s + (I.cspec s).coeffShapes.length ≤ I.topSpec.coeffShapes.length := by
  rw [lenC]
  have := off_le I.P.ell (fun t => (I.cspec t).coeffShapes.length) s
  unfold Inst2.coeffOff; omega
theorem lenP_pos (I : Inst2 F) : 0 < I.topSpec.permSizes.length := by rw [lenP]; omega
theorem lenC_pos (I : Inst2 F) : 0 < I.topSpec.coeffShapes.length := by rw [lenC]; omega
theorem getP0 (I : Inst2 F) (i : Fin I.topSpec.permSizes.length) (h : i.val = 0) :
    I.topSpec.permSizes.get i = I.P.n := by
  obtain ⟨iv, hi⟩ := i
  simp only at h
  subst h
  rfl
theorem getC0 (I : Inst2 F) (i : Fin I.topSpec.coeffShapes.length) (h : i.val = 0) :
    I.topSpec.coeffShapes.get i = (I.P.d * I.P.B, 2 ^ I.P.w - 1) := by
  obtain ⟨iv, hi⟩ := i
  simp only at h
  subst h
  rfl
theorem get_cons_flatten {α : Type} {m : ℕ} (a : α) (L : Fin m → List α) (s : Fin m)
    (i : Fin (a :: (List.ofFn L).flatten).length) (k : ℕ) (hk : k < (L s).length)
    (hi : i.val = 1 + (∑ t : Fin m, if t.val < s.val then (L t).length else 0) + k) :
    (a :: (List.ofFn L).flatten).get i = (L s).get ⟨k, hk⟩ := by
  obtain ⟨iv, hiv⟩ := i
  simp only at hi
  subst hi
  have e : 1 + (∑ t : Fin m, if t.val < s.val then (L t).length else 0) + k =
      ((∑ t : Fin m, if t.val < s.val then (L t).length else 0) + k) + 1 := by omega
  simp only [List.get_eq_getElem, e, List.getElem_cons_succ]
  exact flatten_ofFn_getElem m L s k hk _ rfl _
theorem getP_child (I : Inst2 F) (s : Fin I.P.ell) (i : Fin I.topSpec.permSizes.length)
    (h : I.permOff s ≤ i.val ∧ i.val - I.permOff s < (I.cspec s).permSizes.length) :
    I.topSpec.permSizes.get i = (I.cspec s).permSizes.get ⟨i.val - I.permOff s, h.2⟩ :=
  get_cons_flatten (L := fun s => (I.cspec s).permSizes) I.P.n s i _ h.2
    (by unfold Inst2.permOff at h ⊢; omega)
theorem getC_child (I : Inst2 F) (s : Fin I.P.ell) (i : Fin I.topSpec.coeffShapes.length)
    (h : I.coeffOff s ≤ i.val ∧ i.val - I.coeffOff s < (I.cspec s).coeffShapes.length) :
    I.topSpec.coeffShapes.get i = (I.cspec s).coeffShapes.get ⟨i.val - I.coeffOff s, h.2⟩ :=
  get_cons_flatten (L := fun s => (I.cspec s).coeffShapes) (I.P.d * I.P.B, 2 ^ I.P.w - 1) s i _
    h.2 (by unfold Inst2.coeffOff at h ⊢; omega)
theorem specCoeff0_lt (I : Inst2 F) (r : I.topSpec.Seed) (x : ℕ) :
    specCoeff I.topSpec r 0 x < 2 ^ I.P.w - 1 := by
  have hpos : 0 < 2 ^ I.P.w - 1 := by
    have h1 := I.hw
    have h2 : 2 ≤ 2 ^ I.P.w := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ I.P.w := Nat.pow_le_pow_right (by norm_num) h1
    omega
  unfold specCoeff
  rw [dif_pos (lenC_pos I)]
  split
  · exact (r.2 ⟨0, lenC_pos I⟩ _).isLt
  · exact hpos
theorem seed_coeff_lt (spec : TableSpec) (r : spec.Seed) {k k' : ℕ} (hk : k = k')
    (h : k < spec.coeffShapes.length) (h' : k' < spec.coeffShapes.length) (x : ℕ)
    (hx : x < (spec.coeffShapes.get ⟨k, h⟩).1) :
    (r.2 ⟨k, h⟩ ⟨x, hx⟩).val < (spec.coeffShapes.get ⟨k', h'⟩).2 := by
  subst hk; exact Fin.isLt _
theorem idx_div (B j a : ℕ) (ha : a < B) : (j * B + a) / B = j := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
theorem idx_mod (B j a : ℕ) (ha : a < B) : (j * B + a) % B = a := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
theorem idx_lt (B d j a : ℕ) (hj : j < d) (ha : a < B) : j * B + a < d * B := by
  calc j * B + a < j * B + B := by omega
    _ = (j + 1) * B := by ring
    _ ≤ d * B := Nat.mul_le_mul_right _ hj
theorem permOff_pos (I : Inst2 F) (s : Fin I.P.ell) : 1 ≤ I.permOff s := by
  unfold Inst2.permOff; omega
theorem coeffOff_pos (I : Inst2 F) (s : Fin I.P.ell) : 1 ≤ I.coeffOff s := by
  unfold Inst2.coeffOff; omega
def wP0 (I : Inst2 F) (π : Equiv.Perm (Fin I.P.n)) (i : Fin I.topSpec.permSizes.length)
    (h : i.val = 0) : Equiv.Perm (Fin (I.topSpec.permSizes.get i)) :=
  tp (getP0 I i h).symm π
theorem wC0_lt (I : Inst2 F) (i : Fin I.topSpec.coeffShapes.length) (h : i.val = 0)
    (a : Fin (I.topSpec.coeffShapes.get i).1) : a.val < I.P.d * I.P.B :=
  lt_of_lt_of_eq a.isLt (by rw [getC0 I i h])
theorem wC0_B (I : Inst2 F) (i : Fin I.topSpec.coeffShapes.length) (h : i.val = 0)
    (a : Fin (I.topSpec.coeffShapes.get i).1) : 0 < I.P.B := by
  have := wC0_lt I i h a
  rcases Nat.eq_zero_or_pos I.P.B with hB | hB
  · rw [hB, Nat.mul_zero] at this; omega
  · exact hB
theorem wP0_val (I : Inst2 F) (π : Equiv.Perm (Fin I.P.n)) (i : Fin I.topSpec.permSizes.length)
    (h : i.val = 0) (x : Fin (I.topSpec.permSizes.get i)) :
    (wP0 I π i h x).val = (π ⟨x.val, lt_of_lt_of_eq x.isLt (getP0 I i h)⟩).val :=
  tp_val _ _ _
def wC0 (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w) (α : Fin I.P.d → Fin I.P.B → Fˣ)
    (i : Fin I.topSpec.coeffShapes.length) (h : i.val = 0) :
    Fin (I.topSpec.coeffShapes.get i).1 → Fin (I.topSpec.coeffShapes.get i).2 :=
  fun a => ⟨((unitEquiv I.b hcard).symm
      (α ⟨a.val / I.P.B, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact wC0_lt I i h a)⟩
        ⟨a.val % I.P.B, Nat.mod_lt _ (wC0_B I i h a)⟩)).val,
    lt_of_lt_of_eq (Fin.isLt _) (by rw [getC0 I i h])⟩
def wPs (I : Inst2 F) (s : Fin I.P.ell) (ρ : (I.cspec s).Seed)
    (i : Fin I.topSpec.permSizes.length)
    (h : I.permOff s ≤ i.val ∧ i.val - I.permOff s < (I.cspec s).permSizes.length) :
    Equiv.Perm (Fin (I.topSpec.permSizes.get i)) :=
  tp (getP_child I s i h).symm (ρ.1 ⟨i.val - I.permOff s, h.2⟩)
theorem wPs_val (I : Inst2 F) (s : Fin I.P.ell) (ρ : (I.cspec s).Seed)
    (i : Fin I.topSpec.permSizes.length)
    (h : I.permOff s ≤ i.val ∧ i.val - I.permOff s < (I.cspec s).permSizes.length)
    (x : Fin (I.topSpec.permSizes.get i)) :
    (wPs I s ρ i h x).val = (ρ.1 ⟨i.val - I.permOff s, h.2⟩
      ⟨x.val, lt_of_lt_of_eq x.isLt (getP_child I s i h)⟩).val :=
  tp_val _ _ _
def wCs (I : Inst2 F) (s : Fin I.P.ell) (ρ : (I.cspec s).Seed)
    (i : Fin I.topSpec.coeffShapes.length)
    (h : I.coeffOff s ≤ i.val ∧ i.val - I.coeffOff s < (I.cspec s).coeffShapes.length) :
    Fin (I.topSpec.coeffShapes.get i).1 → Fin (I.topSpec.coeffShapes.get i).2 :=
  fun a => ⟨(ρ.2 ⟨i.val - I.coeffOff s, h.2⟩
      ⟨a.val, lt_of_lt_of_eq a.isLt (by rw [getC_child I s i h])⟩).val,
    lt_of_lt_of_eq (Fin.isLt _) (by rw [getC_child I s i h])⟩
theorem lrOf_eq (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w)
    (b : (I.P.scheme I.b I.ι).LocalSeed) (r : I.topSpec.Seed)
    (hP : r.1 ⟨0, lenP_pos I⟩ = wP0 I b.1 ⟨0, lenP_pos I⟩ rfl)
    (hC : r.2 ⟨0, lenC_pos I⟩ = wC0 I hcard b.2 ⟨0, lenC_pos I⟩ rfl) : I.lrOf r = b := by
  refine Prod.ext ?_ ?_
  · apply Equiv.ext; intro x; apply Fin.ext
    refine (specPerm_val I.topSpec r 0 I.P.n (lenP_pos I) rfl x).trans ?_
    rw [hP]
    exact wP0_val I b.1 _ _ _
  · funext j a
    show unitOf I.b (specCoeff I.topSpec r 0 (j.val * I.P.B + a.val)) = b.2 j a
    rw [specCoeff_eq I.topSpec r 0 _ (lenC_pos I) (idx_lt I.P.B I.P.d _ _ j.isLt a.isLt), hC]
    simp only [wC0, idx_div _ _ _ a.isLt, idx_mod _ _ _ a.isLt, Fin.eta]
    exact (unitEquiv I.b hcard).apply_symm_apply _
theorem cseed_eq (I : Inst2 F) (s : Fin I.P.ell) (ρ : (I.cspec s).Seed) (r : I.topSpec.Seed)
    (hP : ∀ i hc, r.1 i = wPs I s ρ i hc) (hC : ∀ i hc, r.2 i = wCs I s ρ i hc) :
    I.cseed r s = ρ := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · apply Equiv.ext; intro x; apply Fin.ext
    have hK : I.permOff s + k.val < I.topSpec.permSizes.length := by
      have := offP_le I s; omega
    have hc : I.permOff s ≤ (⟨I.permOff s + k.val, hK⟩ : Fin _).val ∧
        (⟨I.permOff s + k.val, hK⟩ : Fin _).val - I.permOff s <
          (I.cspec s).permSizes.length := by
      simp only; omega
    have hg := getP_child I s ⟨I.permOff s + k.val, hK⟩ hc
    simp only [Nat.add_sub_cancel_left] at hg
    show (specPerm I.topSpec r (I.permOff s + k.val) ((I.cspec s).permSizes.get k) x).val =
      (ρ.1 k x).val
    rw [specPerm_val I.topSpec r _ ((I.cspec s).permSizes.get k) hK hg, hP _ hc, wPs_val]
    exact seed_perm_congr (I.cspec s) ρ (by simp) _ k.isLt x.val _ _
  · funext a; apply Fin.ext
    have hK : I.coeffOff s + k.val < I.topSpec.coeffShapes.length := by
      have := offC_le I s; omega
    have hc : I.coeffOff s ≤ (⟨I.coeffOff s + k.val, hK⟩ : Fin _).val ∧
        (⟨I.coeffOff s + k.val, hK⟩ : Fin _).val - I.coeffOff s <
          (I.cspec s).coeffShapes.length := by
      simp only; omega
    have hg := getC_child I s ⟨I.coeffOff s + k.val, hK⟩ hc
    simp only [Nat.add_sub_cancel_left] at hg
    have ha' : a.val < (I.topSpec.coeffShapes.get ⟨I.coeffOff s + k.val, hK⟩).1 :=
      lt_of_lt_of_eq a.isLt (by rw [hg])
    show specCoeff I.topSpec r (I.coeffOff s + k.val) a.val %
      ((I.cspec s).coeffShapes.get k).2 = (ρ.2 k a).val
    rw [specCoeff_eq I.topSpec r _ _ hK ha', hC _ hc]
    show (ρ.2 ⟨I.coeffOff s + k.val - I.coeffOff s, _⟩ ⟨a.val, _⟩).val %
      ((I.cspec s).coeffShapes.get k).2 = (ρ.2 k a).val
    rw [Nat.mod_eq_of_lt (seed_coeff_lt (I.cspec s) ρ (by simp) _ k.isLt _ _)]
    exact seed_coeff_congr (I.cspec s) ρ (by simp) _ k.isLt a.val _ _
theorem wP0_lrOf (I : Inst2 F) (r : I.topSpec.Seed) (i : Fin I.topSpec.permSizes.length)
    (h0 : i.val = 0) : wP0 I (I.lrOf r).1 i h0 = r.1 i := by
  obtain ⟨iv, hi⟩ := i
  simp only at h0
  subst h0
  apply Equiv.ext; intro x; apply Fin.ext
  refine (wP0_val I (I.lrOf r).1 _ _ x).trans ?_
  show (specPerm I.topSpec r 0 I.P.n ⟨x.val, _⟩).val = _
  rw [specPerm_val I.topSpec r 0 I.P.n (lenP_pos I) rfl]
theorem wC0_lrOf (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w) (r : I.topSpec.Seed)
    (i : Fin I.topSpec.coeffShapes.length) (h0 : i.val = 0) :
    wC0 I hcard (I.lrOf r).2 i h0 = r.2 i := by
  obtain ⟨iv, hi⟩ := i
  simp only at h0
  subst h0
  funext x; apply Fin.ext
  show ((unitEquiv I.b hcard).symm (unitOf I.b (specCoeff I.topSpec r 0
    (x.val / I.P.B * I.P.B + x.val % I.P.B)))).val = (r.2 ⟨0, hi⟩ x).val
  rw [Nat.div_add_mod', specCoeff_eq I.topSpec r 0 _ hi x.isLt]
  exact congrArg Fin.val ((unitEquiv I.b hcard).symm_apply_apply (r.2 ⟨0, hi⟩ x))
theorem wPs_cseed (I : Inst2 F) (s : Fin I.P.ell) (r : I.topSpec.Seed)
    (i : Fin I.topSpec.permSizes.length)
    (hc : I.permOff s ≤ i.val ∧ i.val - I.permOff s < (I.cspec s).permSizes.length) :
    wPs I s (I.cseed r s) i hc = r.1 i := by
  apply Equiv.ext; intro x; apply Fin.ext
  rw [wPs_val]
  have hK : I.permOff s + (i.val - I.permOff s) < I.topSpec.permSizes.length := by
    have := i.isLt; omega
  have hfin : (⟨I.permOff s + (i.val - I.permOff s), hK⟩ : Fin _) = i := Fin.ext (by
    simp only; omega)
  have hg : I.topSpec.permSizes.get ⟨I.permOff s + (i.val - I.permOff s), hK⟩ =
      (I.cspec s).permSizes.get ⟨i.val - I.permOff s, hc.2⟩ := by
    rw [hfin]; exact getP_child I s i hc
  show (specPerm I.topSpec r (I.permOff s + (i.val - I.permOff s))
    ((I.cspec s).permSizes.get ⟨i.val - I.permOff s, hc.2⟩) ⟨x.val, _⟩).val = _
  rw [specPerm_val I.topSpec r _ _ hK hg]
  exact seed_perm_congr I.topSpec r (by omega) hK i.isLt x.val _ _
theorem wCs_cseed (I : Inst2 F) (s : Fin I.P.ell) (r : I.topSpec.Seed)
    (i : Fin I.topSpec.coeffShapes.length)
    (hc : I.coeffOff s ≤ i.val ∧ i.val - I.coeffOff s < (I.cspec s).coeffShapes.length) :
    wCs I s (I.cseed r s) i hc = r.2 i := by
  funext x; apply Fin.ext
  have hK : I.coeffOff s + (i.val - I.coeffOff s) < I.topSpec.coeffShapes.length := by
    have := i.isLt; omega
  have hfin : (⟨I.coeffOff s + (i.val - I.coeffOff s), hK⟩ : Fin _) = i := Fin.ext (by
    simp only; omega)
  have hg : I.topSpec.coeffShapes.get ⟨I.coeffOff s + (i.val - I.coeffOff s), hK⟩ =
      (I.cspec s).coeffShapes.get ⟨i.val - I.coeffOff s, hc.2⟩ := by
    rw [hfin]; exact getC_child I s i hc
  have hx' : x.val < (I.topSpec.coeffShapes.get ⟨I.coeffOff s + (i.val - I.coeffOff s), hK⟩).1 :=
    lt_of_lt_of_eq x.isLt (by rw [hfin])
  show specCoeff I.topSpec r (I.coeffOff s + (i.val - I.coeffOff s)) x.val %
    ((I.cspec s).coeffShapes.get ⟨i.val - I.coeffOff s, hc.2⟩).2 = (r.2 i x).val
  rw [specCoeff_eq I.topSpec r _ _ hK hx',
    Nat.mod_eq_of_lt (lt_of_lt_of_eq (Fin.isLt _) (by rw [hg]))]
  exact seed_coeff_congr I.topSpec r (by omega) hK i.isLt x.val _ _
def ow0 (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w)
    (b : (I.P.scheme I.b I.ι).LocalSeed) (r : I.topSpec.Seed) : I.topSpec.Seed :=
  Prod.mk (fun i => if h0 : i.val = 0 then wP0 I b.1 i h0 else r.1 i)
    (fun i => if h0 : i.val = 0 then wC0 I hcard b.2 i h0 else r.2 i)
def owJ (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w) (s : Fin I.P.ell)
    (b : (I.P.scheme I.b I.ι).LocalSeed × (I.cspec s).Seed) (r : I.topSpec.Seed) :
    I.topSpec.Seed :=
  Prod.mk
    (fun i => if h0 : i.val = 0 then wP0 I b.1.1 i h0 else
      if hc : I.permOff s ≤ i.val ∧ i.val - I.permOff s < (I.cspec s).permSizes.length then
        wPs I s b.2 i hc else r.1 i)
    (fun i => if h0 : i.val = 0 then wC0 I hcard b.1.2 i h0 else
      if hc : I.coeffOff s ≤ i.val ∧ i.val - I.coeffOff s < (I.cspec s).coeffShapes.length then
        wCs I s b.2 i hc else r.2 i)
theorem ow0_fst (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w)
    (b : (I.P.scheme I.b I.ι).LocalSeed) (r : I.topSpec.Seed) (i : Fin I.topSpec.permSizes.length) :
    (ow0 I hcard b r).1 i = if h0 : i.val = 0 then wP0 I b.1 i h0 else r.1 i := rfl
theorem ow0_snd (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w)
    (b : (I.P.scheme I.b I.ι).LocalSeed) (r : I.topSpec.Seed)
    (i : Fin I.topSpec.coeffShapes.length) :
    (ow0 I hcard b r).2 i = if h0 : i.val = 0 then wC0 I hcard b.2 i h0 else r.2 i := rfl
theorem owJ_fst (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w) (s : Fin I.P.ell)
    (b : (I.P.scheme I.b I.ι).LocalSeed × (I.cspec s).Seed) (r : I.topSpec.Seed)
    (i : Fin I.topSpec.permSizes.length) :
    (owJ I hcard s b r).1 i = if h0 : i.val = 0 then wP0 I b.1.1 i h0 else
      if hc : I.permOff s ≤ i.val ∧ i.val - I.permOff s < (I.cspec s).permSizes.length then
        wPs I s b.2 i hc else r.1 i := rfl
theorem owJ_snd (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w) (s : Fin I.P.ell)
    (b : (I.P.scheme I.b I.ι).LocalSeed × (I.cspec s).Seed) (r : I.topSpec.Seed)
    (i : Fin I.topSpec.coeffShapes.length) :
    (owJ I hcard s b r).2 i = if h0 : i.val = 0 then wC0 I hcard b.1.2 i h0 else
      if hc : I.coeffOff s ≤ i.val ∧ i.val - I.coeffOff s < (I.cspec s).coeffShapes.length then
        wCs I s b.2 i hc else r.2 i := rfl
theorem ow0_spec (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w) :
    (∀ b r, I.lrOf (ow0 I hcard b r) = b) ∧ (∀ r, ow0 I hcard (I.lrOf r) r = r) ∧
    (∀ b b' r, ow0 I hcard b (ow0 I hcard b' r) = ow0 I hcard b r) := by
  refine ⟨fun b r => lrOf_eq I hcard b _ (by rw [ow0_fst]; exact dif_pos rfl)
    (by rw [ow0_snd]; exact dif_pos rfl), fun r => ?_, fun b b' r => ?_⟩
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [ow0_fst]
      split_ifs with h0
      · exact wP0_lrOf I r i h0
      · rfl
    · rw [ow0_snd]
      split_ifs with h0
      · exact wC0_lrOf I hcard r i h0
      · rfl
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [ow0_fst]
      split_ifs <;> rfl
    · simp only [ow0_snd]
      split_ifs <;> rfl
theorem owJ_spec (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w) (s : Fin I.P.ell) :
    (∀ b r, (I.lrOf (owJ I hcard s b r), I.cseed (owJ I hcard s b r) s) = b) ∧
    (∀ r, owJ I hcard s (I.lrOf r, I.cseed r s) r = r) ∧
    (∀ b b' r, owJ I hcard s b (owJ I hcard s b' r) = owJ I hcard s b r) := by
  refine ⟨fun b r => ?_, fun r => ?_, fun b b' r => ?_⟩
  · refine Prod.ext (lrOf_eq I hcard b.1 _ (by rw [owJ_fst]; exact dif_pos rfl)
      (by rw [owJ_snd]; exact dif_pos rfl))
      (cseed_eq I s b.2 _ (fun i hc => ?_) (fun i hc => ?_))
    · have h0 : ¬ i.val = 0 := by have := permOff_pos I s; omega
      rw [owJ_fst, dif_neg h0, dif_pos hc]
    · have h0 : ¬ i.val = 0 := by have := coeffOff_pos I s; omega
      rw [owJ_snd, dif_neg h0, dif_pos hc]
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [owJ_fst]
      split_ifs with h0 hc
      · exact wP0_lrOf I r i h0
      · exact wPs_cseed I s r i hc
      · rfl
    · rw [owJ_snd]
      split_ifs with h0 hc
      · exact wC0_lrOf I hcard r i h0
      · exact wCs_cseed I s r i hc
      · rfl
  · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simp only [owJ_fst]
      split_ifs <;> rfl
    · simp only [owJ_snd]
      split_ifs <;> rfl
end ASeed
end
open ASeed
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
theorem prU_lrOf (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w)
    (Q : (I.P.scheme I.b I.ι).LocalSeed → Prop) :
    prU (fun r : I.topSpec.Seed => Q (I.lrOf r)) = prU Q := by
  obtain ⟨h1, h2, h3⟩ := ow0_spec I hcard
  exact prU_of_overwrite I.lrOf (ow0 I hcard) h1 h2 h3 Q
theorem prU_lrOf_child (I : Inst2 F) (hcard : Fintype.card F = 2 ^ I.P.w) (s : Fin I.P.ell)
    (Q : (I.P.scheme I.b I.ι).LocalSeed → Prop)
    (R : (I.P.scheme I.b I.ι).LocalSeed → (I.cspec s).Seed → Prop) (δ : ℝ)
    (h : ∀ lr, Q lr → prU (R lr) ≤ δ) (hδ : 0 ≤ δ) :
    prU (fun r : I.topSpec.Seed => Q (I.lrOf r) ∧ R (I.lrOf r) (I.cseed r s)) ≤ δ := by
  obtain ⟨h1, h2, h3⟩ := owJ_spec I hcard s
  have e := prU_of_overwrite (fun r => (I.lrOf r, I.cseed r s)) (owJ I hcard s) h1 h2 h3
    (fun p => Q p.1 ∧ R p.1 p.2)
  exact le_of_eq_of_le e (prU_prod_cond Q R δ h hδ)
theorem seedLink_top (I : Inst2 F) (W : ℕ) (det : ℕ → ℕ) (r : I.topSpec.Seed) :
    SeedLink I.b (I.topSpec.env W det r) I.P.n I.P.d I.P.B (I.lrOf r).1 (I.lrOf r).2 := by
  refine ⟨fun i => ?_, fun p => ?_, fun j a => ?_⟩
  · show (if h : 0 < I.topSpec.permSizes.length then
        if h' : i.val < I.topSpec.permSizes.get ⟨0, h⟩ then (r.1 ⟨0, h⟩ ⟨i.val, h'⟩).val else 0
      else 0) = (specPerm I.topSpec r 0 I.P.n i).val
    rw [dif_pos (lenP_pos I),
      dif_pos (show (i : ℕ) < I.topSpec.permSizes.get ⟨0, lenP_pos I⟩ from i.isLt), specPerm_val I.topSpec r 0 I.P.n (lenP_pos I) rfl]
  · show (if h : 0 < I.topSpec.permSizes.length then
        if h' : p.val < I.topSpec.permSizes.get ⟨0, h⟩ then ((r.1 ⟨0, h⟩).symm ⟨p.val, h'⟩).val
        else 0
      else 0) = ((specPerm I.topSpec r 0 I.P.n).symm p).val
    rw [dif_pos (lenP_pos I),
      dif_pos (show (p : ℕ) < I.topSpec.permSizes.get ⟨0, lenP_pos I⟩ from p.isLt),
      specPerm_symm_val I.topSpec r 0 I.P.n (lenP_pos I) rfl]
  · show specCoeff I.topSpec r 0 (j.val * I.P.B + a.val) + 1 =
      enc I.b ((unitOf I.b (specCoeff I.topSpec r 0 (j.val * I.P.B + a.val)) : Fˣ) : F)
    rw [enc_unitOf I.b _ (specCoeff0_lt I r _)]
theorem topSpec_lengths (I : Inst2 F) :
    I.topSpec.permSizes.length = 1 + ∑ s : Fin I.P.ell, (I.cspec s).permSizes.length ∧
    I.topSpec.coeffShapes.length = 1 + ∑ s : Fin I.P.ell, (I.cspec s).coeffShapes.length ∧
    (∀ s : Fin I.P.ell, I.permOff s + (I.cspec s).permSizes.length ≤ I.topSpec.permSizes.length) ∧
    (∀ s : Fin I.P.ell, I.coeffOff s + (I.cspec s).coeffShapes.length ≤
      I.topSpec.coeffShapes.length) :=
  ⟨lenP I, lenC I, offP_le I, offC_le I⟩
theorem env_child_query (I : Inst2 F) (W : ℕ) (det : ℕ → ℕ) (r : I.topSpec.Seed)
    (s : Fin I.P.ell) (Wc : ℕ) (dc : ℕ → ℕ) (k a : ℕ) :
    ((I.cspec s).env Wc dc (I.cseed r s)).perm k a =
        (if k < (I.cspec s).permSizes.length then
          (I.topSpec.env W det r).perm (I.permOff s + k) a else 0) ∧
    ((I.cspec s).env Wc dc (I.cseed r s)).permInv k a =
        (if k < (I.cspec s).permSizes.length then
          (I.topSpec.env W det r).permInv (I.permOff s + k) a else 0) ∧
    ((I.cspec s).env Wc dc (I.cseed r s)).coeff k a =
        (if k < (I.cspec s).coeffShapes.length then
          (I.topSpec.env W det r).coeff (I.coeffOff s + k) a else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hk : k < (I.cspec s).permSizes.length
    · rw [if_pos hk]
      have hK : I.permOff s + k < I.topSpec.permSizes.length := by
        have := offP_le I s; omega
      have hc : I.permOff s ≤ (⟨I.permOff s + k, hK⟩ : Fin _).val ∧
          (⟨I.permOff s + k, hK⟩ : Fin _).val - I.permOff s < (I.cspec s).permSizes.length := by
        simp only; omega
      have hg := getP_child I s ⟨I.permOff s + k, hK⟩ hc
      simp only [Nat.add_sub_cancel_left] at hg
      show (if h : k < (I.cspec s).permSizes.length then
          if h' : a < (I.cspec s).permSizes.get ⟨k, h⟩ then
            ((I.cseed r s).1 ⟨k, h⟩ ⟨a, h'⟩).val else 0 else 0) =
        (if h : I.permOff s + k < I.topSpec.permSizes.length then
          if h' : a < I.topSpec.permSizes.get ⟨I.permOff s + k, h⟩ then
            (r.1 ⟨I.permOff s + k, h⟩ ⟨a, h'⟩).val else 0 else 0)
      rw [dif_pos hk, dif_pos hK]
      by_cases ha : a < (I.cspec s).permSizes.get ⟨k, hk⟩
      · rw [dif_pos ha, dif_pos (by rw [hg]; exact ha)]
        exact specPerm_val I.topSpec r _ _ hK hg ⟨a, ha⟩
      · rw [dif_neg ha, dif_neg (by rw [hg]; exact ha)]
    · rw [if_neg hk]
      show (if h : k < (I.cspec s).permSizes.length then _ else 0) = 0
      rw [dif_neg hk]
  · by_cases hk : k < (I.cspec s).permSizes.length
    · rw [if_pos hk]
      have hK : I.permOff s + k < I.topSpec.permSizes.length := by
        have := offP_le I s; omega
      have hc : I.permOff s ≤ (⟨I.permOff s + k, hK⟩ : Fin _).val ∧
          (⟨I.permOff s + k, hK⟩ : Fin _).val - I.permOff s < (I.cspec s).permSizes.length := by
        simp only; omega
      have hg := getP_child I s ⟨I.permOff s + k, hK⟩ hc
      simp only [Nat.add_sub_cancel_left] at hg
      show (if h : k < (I.cspec s).permSizes.length then
          if h' : a < (I.cspec s).permSizes.get ⟨k, h⟩ then
            (((I.cseed r s).1 ⟨k, h⟩).symm ⟨a, h'⟩).val else 0 else 0) =
        (if h : I.permOff s + k < I.topSpec.permSizes.length then
          if h' : a < I.topSpec.permSizes.get ⟨I.permOff s + k, h⟩ then
            ((r.1 ⟨I.permOff s + k, h⟩).symm ⟨a, h'⟩).val else 0 else 0)
      rw [dif_pos hk, dif_pos hK]
      by_cases ha : a < (I.cspec s).permSizes.get ⟨k, hk⟩
      · rw [dif_pos ha, dif_pos (by rw [hg]; exact ha)]
        exact specPerm_symm_val I.topSpec r _ _ hK hg ⟨a, ha⟩
      · rw [dif_neg ha, dif_neg (by rw [hg]; exact ha)]
    · rw [if_neg hk]
      show (if h : k < (I.cspec s).permSizes.length then _ else 0) = 0
      rw [dif_neg hk]
  · by_cases hk : k < (I.cspec s).coeffShapes.length
    · rw [if_pos hk]
      have hK : I.coeffOff s + k < I.topSpec.coeffShapes.length := by
        have := offC_le I s; omega
      have hc : I.coeffOff s ≤ (⟨I.coeffOff s + k, hK⟩ : Fin _).val ∧
          (⟨I.coeffOff s + k, hK⟩ : Fin _).val - I.coeffOff s < (I.cspec s).coeffShapes.length := by
        simp only; omega
      have hg := getC_child I s ⟨I.coeffOff s + k, hK⟩ hc
      simp only [Nat.add_sub_cancel_left] at hg
      show (if h : k < (I.cspec s).coeffShapes.length then
          if h' : a < ((I.cspec s).coeffShapes.get ⟨k, h⟩).1 then
            ((I.cseed r s).2 ⟨k, h⟩ ⟨a, h'⟩).val else 0 else 0) =
        (if h : I.coeffOff s + k < I.topSpec.coeffShapes.length then
          if h' : a < (I.topSpec.coeffShapes.get ⟨I.coeffOff s + k, h⟩).1 then
            (r.2 ⟨I.coeffOff s + k, h⟩ ⟨a, h'⟩).val else 0 else 0)
      rw [dif_pos hk, dif_pos hK]
      by_cases ha : a < ((I.cspec s).coeffShapes.get ⟨k, hk⟩).1
      · have ha' : a < (I.topSpec.coeffShapes.get ⟨I.coeffOff s + k, hK⟩).1 := by
          rw [hg]; exact ha
        rw [dif_pos ha, dif_pos ha']
        show specCoeff I.topSpec r (I.coeffOff s + k) a % ((I.cspec s).coeffShapes.get ⟨k, hk⟩).2 = _
        rw [specCoeff_eq I.topSpec r _ a hK ha']
        apply Nat.mod_eq_of_lt
        exact lt_of_lt_of_eq (r.2 ⟨I.coeffOff s + k, hK⟩ ⟨a, ha'⟩).isLt (by rw [hg])
      · rw [dif_neg ha, dif_neg (by rw [hg]; exact ha)]
    · rw [if_neg hk]
      show (if h : k < (I.cspec s).coeffShapes.length then _ else 0) = 0
      rw [dif_neg hk]
end LinearSetReconciliation327.Main.Z
end

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
noncomputable section
def catT (len : ℕ) (f g : ℕ → ℕ) : ℕ → ℕ := fun x => if x < len then f x else g (x - len)
theorem catT_lt (len : ℕ) (f g : ℕ → ℕ) {x : ℕ} (h : x < len) : catT len f g x = f x := if_pos h
theorem catT_add (len : ℕ) (f g : ℕ → ℕ) (y : ℕ) : catT len f g (len + y) = g y := by
  unfold catT; rw [if_neg (by omega), Nat.add_sub_cancel_left]
def Tpl.field (t : Tpl) : ℕ → ℕ
  | 0 => t.Wc
  | 1 => t.fuelDec
  | 2 => t.fuelUp
  | 3 => t.pw
  | 4 => t.bo
  | 5 => t.Mb
  | 6 => t.detBase
  | 7 => t.permOff
  | 8 => t.permCnt
  | 9 => t.coeffOff
  | 10 => t.coeffCnt
  | 11 => t.vsize
  | 12 => t.RS
  | _ => 0
def tplT (tp : ℕ → Tpl) : ℕ → ℕ := fun o => (tp (o / 16)).field (o % 16)
theorem tplT_at (tp : ℕ → Tpl) (κ f : ℕ) (hf : f < 16) : tplT tp (16 * κ + f) = (tp κ).field f := by
  unfold tplT
  rw [show 16 * κ + f = κ * 16 + f by ring, nat_div_mul_add 16 (by norm_num) κ f hf,
    nat_mod_mul_add 16 κ f hf]
theorem tplAt_of_cells (det : ℕ → ℕ) (κ : ℕ) (t : Tpl)
    (h : ∀ f < 13, det (det dTpl + 16 * κ + f) = t.field f) : tplAt det κ = t := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := t
  show Tpl.mk (det (det dTpl + 16 * κ + 0)) (det (det dTpl + 16 * κ + 1))
    (det (det dTpl + 16 * κ + 2)) (det (det dTpl + 16 * κ + 3)) (det (det dTpl + 16 * κ + 4))
    (det (det dTpl + 16 * κ + 5)) (det (det dTpl + 16 * κ + 6)) (det (det dTpl + 16 * κ + 7))
    (det (det dTpl + 16 * κ + 8)) (det (det dTpl + 16 * κ + 9)) (det (det dTpl + 16 * κ + 10))
    (det (det dTpl + 16 * κ + 11)) (det (det dTpl + 16 * κ + 12)) = _
  rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num), h 8 (by norm_num),
    h 9 (by norm_num), h 10 (by norm_num), h 11 (by norm_num), h 12 (by norm_num)]
  rfl
def blkT (Sz : ℕ) (dets : ℕ → ℕ → ℕ) : ℕ → ℕ := fun o => dets (o / Sz) (o % Sz)
theorem blkT_at (Sz : ℕ) (dets : ℕ → ℕ → ℕ) (κ a : ℕ) (ha : a < Sz) :
    blkT Sz dets (κ * Sz + a) = dets κ a := by
  unfold blkT
  rw [nat_div_mul_add Sz (by omega) κ a ha, nat_mod_mul_add Sz κ a ha]
theorem tplAgree_of (E Ec : RAMEnv) (t : Tpl) (hW : Ec.W = t.Wc)
    (hdet : ∀ a ≤ 2 ^ t.Wc, Ec.det a = E.det (t.detBase + a))
    (hp : ∀ k a, k ≤ 2 ^ t.Wc → a ≤ 2 ^ t.Wc →
      Ec.perm k a = if k < t.permCnt then E.perm (t.permOff + k) a else 0)
    (hpi : ∀ k a, k ≤ 2 ^ t.Wc → a ≤ 2 ^ t.Wc →
      Ec.permInv k a = if k < t.permCnt then E.permInv (t.permOff + k) a else 0)
    (hc : ∀ k a, k ≤ 2 ^ t.Wc → a ≤ 2 ^ t.Wc →
      Ec.coeff k a = if k < t.coeffCnt then E.coeff (t.coeffOff + k) a else 0) :
    TplAgree E Ec t := by
  unfold TplAgree EmuAgree
  exact ⟨hW, hdet, hp, hpi, hc⟩
theorem tplAgree_detEnv (E : RAMEnv) (Wc : ℕ) (dc : ℕ → ℕ) (t : Tpl) (hW : Wc = t.Wc)
    (hp : t.permCnt = 0) (hc : t.coeffCnt = 0)
    (hdet : ∀ a ≤ 2 ^ t.Wc, dc a = E.det (t.detBase + a)) :
    TplAgree E (detEnv Wc dc) t := by
  refine tplAgree_of E _ t hW hdet ?_ ?_ ?_
  · intro k a _ _; rw [hp]; rfl
  · intro k a _ _; rw [hp]; rfl
  · intro k a _ _; rw [hc]; rfl
namespace ADet
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (I : Inst2 F) (cF W : ℕ)
def cl : ℕ := Nat.clog 2 I.P.n
def Yb : ℕ := 2 ^ (cF * cl I)
def Sz : ℕ := Yb I cF + 1
def nTpl : ℕ := I.P.ell + I.P.B + 2
def invBase : ℕ := 18 + 2 ^ I.P.w * 2 ^ I.P.w
def powBase : ℕ := invBase I + 2 ^ I.P.w
def tplBase : ℕ := powBase I + I.P.N * I.P.B
def blkBase : ℕ := tplBase I + 16 * nTpl I
def VB : ℕ := wordsOf W I.Mtot + 2
def RSmax : ℕ := 3 * Yb I cF + 1 + I.P.d
def mulT : ℕ → ℕ := fun o => enc I.b (dec I.b (o / 2 ^ I.P.w) * dec I.b (o % 2 ^ I.P.w))
def invT : ℕ → ℕ := fun o => enc I.b (dec I.b o)⁻¹
def powT : ℕ → ℕ := fun o => enc I.b (I.ι (o / I.P.B) ^ (2 * (o % I.P.B) + 1))
def dets : ℕ → ℕ → ℕ := fun κ =>
  if h : κ < I.P.ell then I.cdet ⟨κ, h⟩
  else if κ ≤ I.P.ell + I.P.B then I.pdet (κ - I.P.ell) else I.crdet
def tplC (s : Fin I.P.ell) : Tpl :=
  ⟨I.Ws s, I.cFuelDec, I.cFuelUp, wordsOf (I.Ws s) (I.Ms s), boOf I.Ms s.val, I.Ms s,
    blkBase I + s.val * Sz I cF, I.permOff s, (I.cspec s).permSizes.length, I.coeffOff s,
    (I.cspec s).coeffShapes.length, 2 ^ I.Ws s + 1 + I.P.d,
    2 ^ I.Ws s + 1 + I.P.d + 2 * wordsOf (I.Ws s) (I.Ms s)⟩
def tplP (i : ℕ) : Tpl :=
  ⟨I.Wp i, I.pFuel, 0, 0, 0, 0, blkBase I + (I.P.ell + i) * Sz I cF, 0, 0, 0, 0,
    2 ^ I.Wp i + 1, 2 ^ I.Wp i + 1⟩
def tplR : Tpl :=
  ⟨I.Wcr, I.crFuelDec, I.crFuelUp, wordsOf I.Wcr I.R, boOf I.Ms I.P.ell, I.R,
    blkBase I + (I.P.ell + I.P.B + 1) * Sz I cF, 0, 0, 0, 0, 2 ^ I.Wcr + 1,
    2 ^ I.Wcr + 1 + 2 * wordsOf I.Wcr I.R⟩
def tplOf (κ : ℕ) : Tpl :=
  if h : κ < I.P.ell then tplC I cF ⟨κ, h⟩
  else if κ ≤ I.P.ell + I.P.B then tplP I cF (κ - I.P.ell) else tplR I cF
def hdr : ℕ → ℕ := fun x =>
  [2, I.P.n, I.P.d, I.P.B, I.P.w, I.P.ell, VB I W, VB I W + 4096, I.P.resid, I.Mtot, 18,
    invBase I, powBase I, tplBase I, I.P.N, W, RSmax I cF, VB I W + 128].getD x 0
def det2 : ℕ → ℕ :=
  catT 18 (hdr I cF W) (catT (2 ^ I.P.w * 2 ^ I.P.w) (mulT I) (catT (2 ^ I.P.w) (invT I)
    (catT (I.P.N * I.P.B) (powT I) (catT (16 * nTpl I) (tplT (tplOf I cF))
      (blkT (Sz I cF) (dets I))))))
theorem det2_h (x : ℕ) (hx : x < 18) : det2 I cF W x = hdr I cF W x := catT_lt _ _ _ hx
theorem det2_mul (o : ℕ) (ho : o < 2 ^ I.P.w * 2 ^ I.P.w) : det2 I cF W (18 + o) = mulT I o := by
  unfold det2; rw [catT_add, catT_lt _ _ _ ho]
theorem det2_inv (o : ℕ) (ho : o < 2 ^ I.P.w) : det2 I cF W (invBase I + o) = invT I o := by
  unfold det2 invBase
  rw [Nat.add_assoc, catT_add, catT_add, catT_lt _ _ _ ho]
theorem det2_pow (o : ℕ) (ho : o < I.P.N * I.P.B) : det2 I cF W (powBase I + o) = powT I o := by
  unfold det2 powBase invBase
  rw [show 18 + 2 ^ I.P.w * 2 ^ I.P.w + 2 ^ I.P.w + o =
      18 + (2 ^ I.P.w * 2 ^ I.P.w + (2 ^ I.P.w + o)) by ring, catT_add, catT_add, catT_add,
    catT_lt _ _ _ ho]
theorem det2_tpl (o : ℕ) (ho : o < 16 * nTpl I) :
    det2 I cF W (tplBase I + o) = tplT (tplOf I cF) o := by
  unfold det2 tplBase powBase invBase
  rw [show 18 + 2 ^ I.P.w * 2 ^ I.P.w + 2 ^ I.P.w + I.P.N * I.P.B + o =
      18 + (2 ^ I.P.w * 2 ^ I.P.w + (2 ^ I.P.w + (I.P.N * I.P.B + o))) by ring,
    catT_add, catT_add, catT_add, catT_add, catT_lt _ _ _ ho]
theorem det2_blk (o : ℕ) : det2 I cF W (blkBase I + o) = blkT (Sz I cF) (dets I) o := by
  unfold det2 blkBase tplBase powBase invBase
  rw [show 18 + 2 ^ I.P.w * 2 ^ I.P.w + 2 ^ I.P.w + I.P.N * I.P.B + 16 * nTpl I + o =
      18 + (2 ^ I.P.w * 2 ^ I.P.w + (2 ^ I.P.w + (I.P.N * I.P.B + (16 * nTpl I + o)))) by ring,
    catT_add, catT_add, catT_add, catT_add, catT_add]
theorem det2_blk_at (κ a : ℕ) (ha : a < Sz I cF) :
    det2 I cF W (blkBase I + κ * Sz I cF + a) = dets I κ a := by
  rw [Nat.add_assoc, det2_blk, blkT_at _ _ _ _ ha]
theorem tplAt_det2 (κ : ℕ) (hκ : κ < nTpl I) : tplAt (det2 I cF W) κ = tplOf I cF κ := by
  apply tplAt_of_cells
  intro f hf
  rw [det2_h I cF W dTpl (by decide)]
  show det2 I cF W (tplBase I + 16 * κ + f) = _
  rw [Nat.add_assoc, det2_tpl I cF W _ (by omega), tplT_at _ _ _ (by omega)]
theorem tplOf_child (s : Fin I.P.ell) : tplOf I cF s.val = tplC I cF s := by
  unfold tplOf; rw [dif_pos s.isLt]
theorem tplOf_pin (i : ℕ) (hi : i ≤ I.P.B) : tplOf I cF (I.P.ell + i) = tplP I cF i := by
  unfold tplOf; rw [dif_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem tplOf_cr : tplOf I cF (I.P.ell + I.P.B + 1) = tplR I cF := by
  unfold tplOf; rw [dif_neg (by omega), if_neg (by omega)]
theorem tplAt_child (s : Fin I.P.ell) : tplAt (det2 I cF W) (kapChild s.val) = tplC I cF s := by
  rw [show kapChild s.val = s.val from rfl, tplAt_det2 I cF W _ (by unfold nTpl; omega),
    tplOf_child]
theorem tplAt_pin (i : ℕ) (hi : i ≤ I.P.B) :
    tplAt (det2 I cF W) (kapPin I.P.ell i) = tplP I cF i := by
  rw [show kapPin I.P.ell i = I.P.ell + i from rfl, tplAt_det2 I cF W _ (by unfold nTpl; omega),
    tplOf_pin I cF i hi]
theorem tplAt_cr : tplAt (det2 I cF W) (kapCR I.P.ell I.P.B) = tplR I cF := by
  rw [show kapCR I.P.ell I.P.B = I.P.ell + I.P.B + 1 from rfl,
    tplAt_det2 I cF W _ (by unfold nTpl; omega), tplOf_cr]
theorem dets_child (s : Fin I.P.ell) : dets I s.val = I.cdet s := by
  unfold dets; rw [dif_pos s.isLt]
theorem dets_pin (i : ℕ) (hi : i ≤ I.P.B) : dets I (I.P.ell + i) = I.pdet i := by
  unfold dets; rw [dif_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem dets_cr : dets I (I.P.ell + I.P.B + 1) = I.crdet := by
  unfold dets; rw [dif_neg (by omega), if_neg (by omega)]
theorem h_mode : det2 I cF W dMode = 2 := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_n : det2 I cF W dN = I.P.n := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_d : det2 I cF W dD = I.P.d := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_B : det2 I cF W dB = I.P.B := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_w : det2 I cF W dW = I.P.w := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_ell : det2 I cF W dEll = I.P.ell := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_VB : det2 I cF W dVB = VB I W := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_free : det2 I cF W dFree = VB I W + 4096 := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_T : det2 I cF W dT = I.P.resid := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_M : det2 I cF W dM = I.Mtot := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_mul : det2 I cF W dMul = 18 := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_inv : det2 I cF W dInv = invBase I := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_pow : det2 I cF W dPow = powBase I := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_tpl : det2 I cF W dTpl = tplBase I := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_NN : det2 I cF W dNN = I.P.N := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_TW : det2 I cF W dTW = W := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_RS : det2 I cF W dRSmax = RSmax I cF := by rw [det2_h I cF W _ (by decide)]; rfl
theorem h_cfg : det2 I cF W dCfg = VB I W + 128 := by rw [det2_h I cF W _ (by decide)]; rfl
theorem det2_field (hB : 1 ≤ I.P.B) : FieldTables I.b I.ι (det2 I cF W) I.P.N I.P.B := by
  have hE : ∀ z : F, encF I.b z = enc I.b z := fun _ => rfl
  refine ⟨fun x y => ?_, fun x => ?_, fun v hv a ha => ?_⟩
  · rw [h_mul, hE, hE, hE, Nat.add_assoc]
    have hx := enc_lt I.b x
    have hy := enc_lt I.b y
    have ho : enc I.b x * 2 ^ I.P.w + enc I.b y < 2 ^ I.P.w * 2 ^ I.P.w := by
      have : (enc I.b x + 1) * 2 ^ I.P.w ≤ 2 ^ I.P.w * 2 ^ I.P.w :=
        Nat.mul_le_mul_right _ hx
      nlinarith
    rw [det2_mul I cF W _ ho]
    unfold mulT
    rw [nat_div_mul_add _ (by positivity) _ _ hy, nat_mod_mul_add _ _ _ hy, dec_enc, dec_enc]
  · rw [h_inv, hE, hE, det2_inv I cF W _ (enc_lt I.b x)]
    unfold invT
    rw [dec_enc]
  · rw [h_pow, hE, Nat.add_assoc]
    have ho : v * I.P.B + a < I.P.N * I.P.B := by
      have : (v + 1) * I.P.B ≤ I.P.N * I.P.B := Nat.mul_le_mul_right _ hv
      nlinarith
    rw [det2_pow I cF W _ ho]
    unfold powT
    rw [nat_div_mul_add _ (by omega) _ _ ha, nat_mod_mul_add _ _ _ ha]
section Nums
variable {progs : List Program} {I cF}
theorem n_two (H : Hyps2 progs cF I) : 2 ≤ I.P.n := le_trans H.args.1 H.args.2.1
theorem cF_pos (H : Hyps2 progs cF I) : 1 ≤ cF := by
  rcases H.rW with ⟨h1, -, h3⟩
  by_contra hc
  have h0 : cF = 0 := by omega
  rw [h0, Nat.zero_mul] at h3
  omega
theorem cl_pos (H : Hyps2 progs cF I) : 1 ≤ cl I :=
  Nat.clog_pos (by norm_num) (n_two H)
theorem n_le_X : I.P.n ≤ 2 ^ cl I := Nat.le_pow_clog (by norm_num) _
theorem N_succ_le (H : Hyps2 progs cF I) : I.P.N + 1 ≤ I.P.n := comp_N_succ_le H.args.1 H.reg.1
theorem w_le_cl (H : Hyps2 progs cF I) : I.P.w ≤ cl I := by
  have h1 : ⌈lg (((I.P.N + 1 : ℕ) : ℝ))⌉₊ ≤ Nat.clog 2 (I.P.N + 1) :=
    comp_ceil_lg_le_clog (by omega)
  have h2 : I.P.w = ⌈lg (((I.P.N + 1 : ℕ) : ℝ))⌉₊ := by
    unfold TopParams.w; push_cast; rfl
  have h3 := Nat.clog_mono_right 2 (N_succ_le H)
  unfold cl; omega
theorem B_le_N : I.P.B ≤ I.P.N := min_le_left _ _
theorem resid_le : I.P.resid ≤ I.P.n := min_le_left _ _
theorem two_d_lt (H : Hyps2 progs cF I) : 2 * I.P.d < I.P.n := by
  have h := H.reg.1
  have h2 : ((2 * I.P.d : ℕ) : ℝ) < (I.P.n : ℝ) := by push_cast; linarith
  exact_mod_cast h2
theorem B_pos (H : Hyps2 progs cF I) : 1 ≤ I.P.B := by
  have hn := n_two H
  have hd : 1 ≤ I.P.d := le_trans (by norm_num) H.args.1
  have hN : 1 ≤ I.P.N := by
    have : 0 < (I.P.n : ℝ) / (I.P.d : ℝ) := by
      have : (0 : ℝ) < I.P.n := by exact_mod_cast (by omega : 0 < I.P.n)
      have : (0 : ℝ) < I.P.d := by exact_mod_cast (by omega : 0 < I.P.d)
      positivity
    exact Nat.ceil_pos.mpr this
  have h2 : 1 ≤ ⌈(I.P.C' : ℝ) * lg (I.P.lgn + 2)⌉₊ := by
    have hC : (1 : ℝ) ≤ I.P.C' := by exact_mod_cast H.hC'
    have hl : (1 : ℝ) ≤ I.P.lgn := one_le_lg hn
    have hl2 : 0 < lg (I.P.lgn + 2) := Real.logb_pos (by norm_num) (by linarith)
    exact Nat.ceil_pos.mpr (by positivity)
  exact le_min hN h2
theorem Ws_le (H : Hyps2 progs cF I) (s : Fin I.P.ell) : I.Ws s ≤ cF * cl I := (H.cW s).2.2
theorem pow_le_Yb {a : ℕ} (h : a ≤ cF * cl I) : 2 ^ a ≤ Yb I cF :=
  Nat.pow_le_pow_right (by norm_num) h
theorem lt_Sz {a : ℕ} (h : a ≤ cF * cl I) : 2 ^ a < Sz I cF := by
  have := pow_le_Yb (I := I) h; unfold Sz; omega
theorem Ms_le (H : Hyps2 progs cF I) (s : Fin I.P.ell) : I.Ms s ≤ Yb I cF * Yb I cF := by
  have h1 := comp_le_mul_of_wordsOf_le (by have := (H.cW s).1; omega) (H.cWords s)
  have h2 := pow_le_Yb (I := I) (Ws_le H s)
  have h3 : I.Ws s ≤ 2 ^ I.Ws s := Nat.lt_two_pow_self.le
  calc I.Ms s ≤ I.Ws s * 2 ^ I.Ws s := h1
    _ ≤ Yb I cF * Yb I cF := Nat.mul_le_mul (le_trans h3 h2) h2
theorem R_le (H : Hyps2 progs cF I) : I.R ≤ Yb I cF * Yb I cF := by
  have h1 := comp_le_mul_of_wordsOf_le (by have := H.rW.1; omega) H.rWords
  have h2 := pow_le_Yb (I := I) H.rW.2.2
  have h3 : I.Wcr ≤ 2 ^ I.Wcr := Nat.lt_two_pow_self.le
  calc I.R ≤ I.Wcr * 2 ^ I.Wcr := h1
    _ ≤ Yb I cF * Yb I cF := Nat.mul_le_mul (le_trans h3 h2) h2
theorem Mtot_le (H : Hyps2 progs cF I) : I.Mtot ≤ (I.P.ell + 1) * (Yb I cF * Yb I cF) := by
  have h1 : boOf I.Ms I.P.ell ≤ I.P.ell * (Yb I cF * Yb I cF) := by
    unfold boOf
    calc (∑ t : Fin I.P.ell, if t.val < I.P.ell then I.Ms t else 0)
        ≤ ∑ _t : Fin I.P.ell, Yb I cF * Yb I cF := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs
          · exact Ms_le H t
          · exact Nat.zero_le _
      _ = I.P.ell * (Yb I cF * Yb I cF) := by simp
  have h2 := R_le H
  show boOf I.Ms I.P.ell + I.R ≤ _
  rw [Nat.add_mul, one_mul]; omega
theorem permLen_le (H : Hyps2 progs cF I) :
    I.topSpec.permSizes.length ≤ 1 + I.P.ell * Yb I cF := by
  rw [(topSpec_lengths I).1]
  have : ∑ s : Fin I.P.ell, (I.cspec s).permSizes.length ≤ ∑ _s : Fin I.P.ell, Yb I cF :=
    Finset.sum_le_sum fun s _ => le_trans (H.cFits s).1 (pow_le_Yb (Ws_le H s))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega
theorem coeffLen_le (H : Hyps2 progs cF I) :
    I.topSpec.coeffShapes.length ≤ 1 + I.P.ell * Yb I cF := by
  rw [(topSpec_lengths I).2.1]
  have : ∑ s : Fin I.P.ell, (I.cspec s).coeffShapes.length ≤ ∑ _s : Fin I.P.ell, Yb I cF :=
    Finset.sum_le_sum fun s _ => le_trans (H.cFits s).2.1 (pow_le_Yb (Ws_le H s))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega
end Nums
theorem detBase_lt (κ Wc : ℕ) (hκ : κ < nTpl I) (hWc : Wc ≤ cF * cl I)
    (hblk : blkBase I + nTpl I * Sz I cF < 2 ^ W) :
    blkBase I + κ * Sz I cF + 2 ^ Wc < 2 ^ W := by
  have h1 := lt_Sz (I := I) hWc
  have h2 : (κ + 1) * Sz I cF ≤ nTpl I * Sz I cF := Nat.mul_le_mul_right _ hκ
  rw [Nat.add_mul, one_mul] at h2
  omega
def TplLt (W RSm : ℕ) (t : Tpl) : Prop :=
  t.fuelDec < 2 ^ W ∧ t.fuelUp < 2 ^ W ∧ t.detBase + 2 ^ t.Wc < 2 ^ W ∧
    t.permOff + t.permCnt < 2 ^ W ∧ t.coeffOff + t.coeffCnt < 2 ^ W ∧
    t.vsize + 2 * t.pw ≤ t.RS ∧ t.pw ≤ t.vsize ∧ t.RS ≤ RSm
theorem tplOf_lt {progs : List Program} (H : Hyps2 progs cF I) (hWY : cF * cl I + 2 ≤ W)
    (hblk : blkBase I + nTpl I * Sz I cF < 2 ^ W) (hlen : 1 + I.P.ell * Yb I cF < 2 ^ W)
    (κ : ℕ) (hκ : κ ≤ I.P.ell + I.P.B + 1) : TplLt W (RSmax I cF) (tplOf I cF κ) := by
  have hY : Yb I cF < 2 ^ W := by
    unfold Yb; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hf := H.fuels
  have hYd : Yb I cF = 2 ^ (cF * Nat.clog 2 I.P.n) := rfl
  unfold tplOf
  split_ifs with h1 h2
  · 
    set s : Fin I.P.ell := ⟨κ, h1⟩
    have hp := (topSpec_lengths I).2.2.1 s
    have hc := (topSpec_lengths I).2.2.2 s
    have hpl := permLen_le H
    have hcl := coeffLen_le H
    have hw := H.cWords s
    have hy := pow_le_Yb (I := I) (Ws_le H s)
    refine ⟨by show I.cFuelDec < _; omega, by show I.cFuelUp < _; omega,
      detBase_lt I cF W κ _ (by unfold nTpl; omega) (Ws_le H s) hblk,
      by show I.permOff s + (I.cspec s).permSizes.length < _; omega,
      by show I.coeffOff s + (I.cspec s).coeffShapes.length < _; omega, le_refl _,
      by show wordsOf (I.Ws s) (I.Ms s) ≤ 2 ^ I.Ws s + 1 + I.P.d; omega, ?_⟩
    show 2 ^ I.Ws s + 1 + I.P.d + 2 * wordsOf (I.Ws s) (I.Ms s) ≤ 3 * Yb I cF + 1 + I.P.d
    omega
  · 
    have hi : κ - I.P.ell ≤ I.P.B := by omega
    have hy := pow_le_Yb (I := I) (H.pW _ hi).2
    have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
    refine ⟨by show I.pFuel < _; omega, hpos, ?_, by show 0 + 0 < _; omega,
      by show 0 + 0 < _; omega, by show 2 ^ I.Wp (κ - I.P.ell) + 1 + 2 * 0 ≤ 2 ^ I.Wp (κ - I.P.ell) + 1; omega, Nat.zero_le _, ?_⟩
    · show blkBase I + (I.P.ell + (κ - I.P.ell)) * Sz I cF + 2 ^ I.Wp (κ - I.P.ell) < 2 ^ W
      exact detBase_lt I cF W _ _ (by unfold nTpl; omega) (H.pW _ hi).2 hblk
    · show 2 ^ I.Wp (κ - I.P.ell) + 1 ≤ 3 * Yb I cF + 1 + I.P.d
      omega
  · 
    have hy := pow_le_Yb (I := I) H.rW.2.2
    have hw := H.rWords
    have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
    refine ⟨by show I.crFuelDec < _; omega, by show I.crFuelUp < _; omega,
      detBase_lt I cF W _ _ (by unfold nTpl; omega) H.rW.2.2 hblk, by show 0 + 0 < _; omega,
      by show 0 + 0 < _; omega, le_refl _,
      by show wordsOf I.Wcr I.R ≤ 2 ^ I.Wcr + 1; omega, ?_⟩
    show 2 ^ I.Wcr + 1 + 2 * wordsOf I.Wcr I.R ≤ 3 * Yb I cF + 1 + I.P.d
    omega
theorem m2ok {progs : List Program} (H : Hyps2 progs cF I) (r : I.topSpec.Seed) (E : RAMEnv)
    (hEd : E.det = det2 I cF W) (hEW : E.W = W)
    (hseed : SeedLink I.b E I.P.n I.P.d I.P.B (I.lrOf r).1 (I.lrOf r).2)
    (hq : ∀ (s : Fin I.P.ell) (k a : ℕ),
      ((I.cspec s).env (I.Ws s) (I.cdet s) (I.cseed r s)).perm k a =
        (if k < (I.cspec s).permSizes.length then E.perm (I.permOff s + k) a else 0) ∧
      ((I.cspec s).env (I.Ws s) (I.cdet s) (I.cseed r s)).permInv k a =
        (if k < (I.cspec s).permSizes.length then E.permInv (I.permOff s + k) a else 0) ∧
      ((I.cspec s).env (I.Ws s) (I.cdet s) (I.cseed r s)).coeff k a =
        (if k < (I.cspec s).coeffShapes.length then E.coeff (I.coeffOff s + k) a else 0)) :
    M2OK progs E (I.D r) := by
  have eC : ∀ s : Fin I.P.ell, tplAt E.det (kapChild s.val) = tplC I cF s := fun s => by
    rw [hEd]; exact tplAt_child I cF W s
  have eP : ∀ i ≤ I.P.B, tplAt E.det (kapPin I.P.ell i) = tplP I cF i := fun i hi => by
    rw [hEd]; exact tplAt_pin I cF W i hi
  have eR : tplAt E.det (kapCR I.P.ell I.P.B) = tplR I cF := by
    rw [hEd]; exact tplAt_cr I cF W
  have hB := B_pos H
  refine
  { mode := by rw [hEd]; exact h_mode I cF W
    hn := by rw [hEd]; exact h_n I cF W
    hd := by rw [hEd]; exact h_d I cF W
    hB := by rw [hEd]; exact h_B I cF W
    hw := by rw [hEd]; exact h_w I cF W
    hell := by rw [hEd]; exact h_ell I cF W
    hNN := by rw [hEd]; exact h_NN I cF W
    ht := by rw [hEd]; exact h_T I cF W
    hM := by rw [hEd]; exact h_M I cF W
    hTW := by rw [hEd, hEW]; exact h_TW I cF W
    hcfg := by rw [hEd, h_cfg, h_VB]
    d_pos := le_trans (by norm_num) H.args.1
    d_lt := two_d_lt H
    w_pos := I.hw
    B_pos := hB
    field := by rw [hEd]; exact det2_field I cF W hB
    addr := H.addr
    seed := hseed
    tplC := fun s => by
      have e : tplAt E.det (kapChild s.val) = tplC I cF s := eC s
      rw [e]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      refine tplAgree_of E _ (tplC I cF s) rfl ?_ (fun k a _ _ => (hq s k a).1)
        (fun k a _ _ => (hq s k a).2.1) (fun k a _ _ => (hq s k a).2.2)
      intro a ha
      have ha' : a < Sz I cF := lt_of_le_of_lt ha (lt_Sz (Ws_le H s))
      show I.cdet s a = E.det (blkBase I + s.val * Sz I cF + a)
      rw [hEd, det2_blk_at I cF W _ _ ha']
      exact (congrFun (dets_child I s) a).symm
    tplP := fun i hi => by
      have e : tplAt E.det (kapPin (I.D r).P.ell i) = tplP I cF i := eP i hi
      rw [e]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      refine tplAgree_detEnv E (I.Wp i) (I.pdet i) (tplP I cF i) rfl rfl rfl ?_
      intro a ha
      have ha' : a < Sz I cF := lt_of_le_of_lt ha (lt_Sz (H.pW i hi).2)
      show I.pdet i a = E.det (blkBase I + (I.P.ell + i) * Sz I cF + a)
      rw [hEd, det2_blk_at I cF W _ _ ha', dets_pin I i hi]
    tplR := by
      have e : tplAt E.det (kapCR (I.D r).P.ell (I.D r).P.B) = tplR I cF := eR
      rw [e]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      refine tplAgree_detEnv E I.Wcr I.crdet (tplR I cF) rfl rfl rfl ?_
      intro a ha
      have ha' : a < Sz I cF := lt_of_le_of_lt ha (lt_Sz H.rW.2.2)
      show I.crdet a = E.det (blkBase I + (I.P.ell + I.P.B + 1) * Sz I cF + a)
      rw [hEd, det2_blk_at I cF W _ _ ha', dets_cr I]
    togC := fun s => by
      have e : tplAt E.det (kapChild s.val) = tplC I cF s := eC s
      rw [e]; exact H.cTog s _
    togR := by
      have e : tplAt E.det (kapCR (I.D r).P.ell (I.D r).P.B) = tplR I cF := eR
      rw [e]; exact H.rTog
    decC := fun s y J hJ hJd => by
      have e : tplAt E.det (kapChild s.val) = tplC I cF s := eC s
      rw [e]; exact H.cDec s _ y J hJ hJd
    pin := fun i hi y => by
      have e : tplAt E.det (kapPin (I.D r).P.ell i) = tplP I cF i := eP i hi
      rw [e]; exact H.pDec i hi y }
theorem room2 {progs : List Program} (H : Hyps2 progs cF I) (r : I.topSpec.Seed) (E : RAMEnv)
    (hEd : E.det = det2 I cF W) (hEW : E.W = W) (hW8 : 8 ≤ W) (hWY : cF * cl I + 2 ≤ W)
    (hblk : blkBase I + nTpl I * Sz I cF < 2 ^ W)
    (hpool : VB I W + 4096 + 2 ^ 20 * (I.P.d + 2) * (I.P.ell + I.P.B + 2) *
      (I.P.n + I.P.resid + RSmax I cF + 2) < 2 ^ W)
    (hMt : I.Mtot + W ≤ 2 ^ W) (hlen : 1 + I.P.ell * Yb I cF < 2 ^ W) :
    Room2 E (I.D r) := by
  have hn := n_le_X (I := I)
  have hpX : ∀ a, cl I ≤ a → I.P.n ≤ 2 ^ a := fun a h =>
    le_trans hn (Nat.pow_le_pow_right (by norm_num) h)
  have hdn := H.args.2.1
  refine
  { W_ge := by rw [hEW]; exact hW8
    Ws_le := fun s => by
      show I.Ws s + 2 ≤ E.W ∧ 1 ≤ I.Ws s ∧ I.P.d ≤ 2 ^ I.Ws s
      rw [hEW]
      have h1 := H.cW s
      have h2 := Ws_le H s
      exact ⟨by omega, h1.1, le_trans hdn (hpX _ h1.2.1)⟩
    Wp_le := fun i hi => by
      show I.Wp i + 2 ≤ E.W ∧ 1 ≤ I.Wp i
      rw [hEW]
      have h1 := H.pW i hi
      have h2 : I.Wp i ≤ cF * cl I := h1.2
      exact ⟨by omega, h1.1⟩
    Wcr_le := by
      show I.Wcr + 2 ≤ E.W ∧ 1 ≤ I.Wcr ∧ I.P.n ≤ 2 ^ I.Wcr
      rw [hEW]
      have h1 := H.rW
      have h2 : I.Wcr ≤ cF * cl I := h1.2.2
      exact ⟨by omega, h1.1, hpX _ h1.2.1⟩
    tpl_lt := fun κ hκ => by
      have hκ' : κ ≤ I.P.ell + I.P.B + 1 := hκ
      have e : tplAt E.det κ = tplOf I cF κ := by
        rw [hEd]; exact tplAt_det2 I cF W κ (by unfold nTpl; omega)
      rw [e, hEW, hEd, h_RS]
      exact tplOf_lt I cF W H hWY hblk hlen κ hκ'
    payload := by
      show wordsOf E.W I.Mtot + 2 ≤ E.det dVB ∧ I.Mtot + E.W ≤ 2 ^ E.W
      rw [hEW, hEd, h_VB]
      exact ⟨le_refl _, hMt⟩
    work := by rw [hEd, h_VB, h_free]
    pool := by
      show E.det dFree + 2 ^ 20 * (I.P.d + 2) * (I.P.ell + I.P.B + 2) *
        (I.P.n + I.P.resid + E.det dRSmax + 2) < 2 ^ E.W
      rw [hEd, hEW, h_free, h_RS]
      exact hpool
    tplBase := by
      show E.det dTpl + 16 * (I.P.ell + I.P.B + 1 + 1) < 2 ^ E.W
      rw [hEd, hEW, h_tpl]
      have h1 : tplBase I + 16 * (I.P.ell + I.P.B + 1 + 1) = blkBase I := by
        unfold blkBase nTpl; ring
      omega
    pwC_le := fun s => H.cWords s
    pwR_le := H.rWords
    pwP_le := fun i hi => H.pWords i hi
    tbl := by
      show E.det dMul + 2 ^ (2 * I.P.w) ≤ 2 ^ E.W ∧ E.det dPow + I.P.N * I.P.B ≤ 2 ^ E.W
      rw [hEd, hEW, h_mul, h_pow]
      have h1 : 18 + 2 ^ (2 * I.P.w) = invBase I := by
        unfold invBase; rw [two_mul, pow_add]
      have h2 : powBase I = invBase I + 2 ^ I.P.w := rfl
      have h3 : tplBase I = powBase I + I.P.N * I.P.B := rfl
      have h4 : blkBase I = tplBase I + 16 * nTpl I := rfl
      have h5 : blkBase I < 2 ^ W := lt_of_le_of_lt (Nat.le_add_right _ _) hblk
      have h6 : tplBase I ≤ blkBase I := by rw [h4]; exact Nat.le_add_right _ _
      have h7 : invBase I ≤ tplBase I := by rw [h3, h2, Nat.add_assoc]; exact Nat.le_add_right _ _
      constructor
      · rw [h1]; exact le_trans h7 (le_trans h6 h5.le)
      · rw [← h3]; exact le_trans h6 h5.le
    inv := by
      show E.det dInv + 2 ^ I.P.w ≤ 2 ^ E.W
      rw [hEd, hEW, h_inv]
      have h2 : powBase I = invBase I + 2 ^ I.P.w := rfl
      have h3 : tplBase I = powBase I + I.P.N * I.P.B := rfl
      have h4 : blkBase I = tplBase I + 16 * nTpl I := rfl
      have h5 : blkBase I < 2 ^ W := lt_of_le_of_lt (Nat.le_add_right _ _) hblk
      have h6 : tplBase I ≤ blkBase I := by rw [h4]; exact Nat.le_add_right _ _
      have h7 : powBase I ≤ tplBase I := by rw [h3]; exact Nat.le_add_right _ _
      rw [← h2]; exact le_trans h7 (le_trans h6 h5.le) }
theorem wordsOf_le_self (W M : ℕ) (hW : 1 ≤ W) : wordsOf W M ≤ M := by
  unfold wordsOf
  have h1 : M ≤ W * M := Nat.le_mul_of_pos_left M hW
  exact (Nat.div_le_iff_le_mul_add_pred (by omega)).2 (by omega)
theorem ar_Q4 (Q : ℕ) (hQ2 : 2 ≤ Q) : 16 ≤ Q ^ 4 ∧ Q * Q * Q * 2 ≤ Q ^ 4 ∧ Q * Q * 2 ≤ Q * Q * Q ∧
    Q * 2 ≤ Q * Q := by
  refine ⟨?_, ?_, Nat.mul_le_mul_left _ hQ2, Nat.mul_le_mul_left _ hQ2⟩
  · calc 16 = 2 ^ 4 := by norm_num
      _ ≤ Q ^ 4 := Nat.pow_le_pow_left hQ2 4
  · have : Q ^ 4 = Q * Q * Q * Q := by ring
    rw [this]; exact Nat.mul_le_mul_left _ hQ2
theorem ar_blk (Q tw N B ell Y : ℕ) (hQ2 : 2 ≤ Q) (hw : tw ≤ Q) (hN : N ≤ Q) (hB : B ≤ Q)
    (hell : ell ≤ Q * Q) (hY : Y ≤ Q) :
    18 + tw * tw + tw + N * B + 16 * (ell + B + 2) + (ell + B + 2) * (Y + 1) < Q ^ 4 * 2 ^ 27 := by
  obtain ⟨h4, h3, h2, h1⟩ := ar_Q4 Q hQ2
  have e1 : tw * tw ≤ Q * Q := Nat.mul_le_mul hw hw
  have e2 : N * B ≤ Q * Q := Nat.mul_le_mul hN hB
  have e3 : (ell + B + 2) * (Y + 1) ≤ (Q * Q + Q + 2) * (Q + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith
theorem ar_pool (Q VB M d ell B S : ℕ) (hQ2 : 2 ≤ Q) (hVB : VB ≤ M + 2)
    (hM : M ≤ (Q * Q + 1) * (Q * Q)) (h1 : d + 2 ≤ 2 * Q) (h2 : ell + B + 2 ≤ 2 * (Q * Q))
    (h3 : S ≤ 8 * Q) :
    VB + 4096 + 2 ^ 20 * (d + 2) * (ell + B + 2) * S < Q ^ 4 * 2 ^ 27 := by
  obtain ⟨h4, h5, h6, h7⟩ := ar_Q4 Q hQ2
  have h8 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  nlinarith
theorem ar_mt (Q M W : ℕ) (hQ2 : 2 ≤ Q) (hM : M ≤ (Q * Q + 1) * (Q * Q)) (hW : W ≤ 4 * Q + 27) :
    M + W ≤ Q ^ 4 * 2 ^ 27 := by
  obtain ⟨h4, h5, h6, h7⟩ := ar_Q4 Q hQ2
  nlinarith
theorem ar_len (Q x : ℕ) (hQ2 : 2 ≤ Q) (hx : x ≤ Q * Q * Q) : 1 + x < Q ^ 4 * 2 ^ 27 := by
  obtain ⟨h4, h5, h6, h7⟩ := ar_Q4 Q hQ2
  nlinarith
theorem ar_QQ (Q : ℕ) (hQ2 : 2 ≤ Q) : Q * Q ≤ Q ^ 4 * 2 ^ 27 := by
  obtain ⟨h4, h5, h6, h7⟩ := ar_Q4 Q hQ2
  nlinarith
theorem ar_width (c cF : ℕ) (L : ℝ) (hL : 1 ≤ L) (hcL : (c : ℝ) ≤ L + 1) :
    (((c + cF * c) * 4 + 27 : ℕ) : ℝ) ≤ (8 * (cF : ℝ) + 35) * L := by
  have hcF0 : (0 : ℝ) ≤ (cF : ℝ) := by positivity
  have h1 : (cF : ℝ) * c ≤ (cF : ℝ) * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) hcF0
  push_cast
  nlinarith
end ADet
end
theorem exists_det2 (progs : List Program) (cF : ℕ) : ∃ cW : ℝ, 0 < cW ∧
    ∀ {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (I : Inst2 F), Hyps2 progs cF I →
    ∃ (W : ℕ) (det : ℕ → ℕ),
      WidthOK W I.P.n cW (lg I.P.n) ∧ I.topSpec.Fits W ∧ wordsOf W I.Mtot < 2 ^ W ∧ 8 ≤ W ∧
      det dMode = 2 ∧ det dVB + 4096 < 2 ^ W ∧
      (∀ s : Fin I.P.ell, (tplAt det (kapChild s.val)).fuelUp = I.cFuelUp ∧
        (tplAt det (kapChild s.val)).fuelDec = I.cFuelDec) ∧
      (∀ i ≤ I.P.B, (tplAt det (kapPin I.P.ell i)).fuelDec = I.pFuel) ∧
      (tplAt det (kapCR I.P.ell I.P.B)).fuelUp = I.crFuelUp ∧
      (tplAt det (kapCR I.P.ell I.P.B)).fuelDec = I.crFuelDec ∧
      ∀ r : I.topSpec.Seed, M2OK progs (I.topSpec.env W det r) (I.D r) ∧
        Room2 (I.topSpec.env W det r) (I.D r) := by
  refine ⟨8 * (cF : ℝ) + 35, by positivity, ?_⟩
  intro F _ _ _ I H
  obtain ⟨c, hc⟩ : ∃ c, ADet.cl I = c := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = c + cF * c := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = q * 4 + 27 := ⟨_, rfl⟩
  refine ⟨W, ADet.det2 I cF W, ?_⟩
  have hcF := ADet.cF_pos H
  have hc1 : 1 ≤ c := hc ▸ ADet.cl_pos H
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ q := ⟨_, rfl⟩
  have hpowW : 2 ^ W = Q ^ 4 * 2 ^ 27 := by rw [hW, hQ, pow_add, pow_mul]
  have hXQ : 2 ^ c ≤ Q := by rw [hQ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hYQ : ADet.Yb I cF ≤ Q := by
    unfold ADet.Yb; rw [hc, hQ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ2 : 2 ≤ Q := le_trans (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc1) hXQ
  have hnX : I.P.n ≤ 2 ^ c := hc ▸ ADet.n_le_X (I := I)
  have hnQ : I.P.n ≤ Q := le_trans hnX hXQ
  have hdQ : I.P.d ≤ Q := le_trans H.args.2.1 hnQ
  have hNQ : I.P.N ≤ Q := by have := ADet.N_succ_le H; omega
  have hBQ : I.P.B ≤ Q := le_trans ADet.B_le_N hNQ
  have hrQ : I.P.resid ≤ Q := le_trans ADet.resid_le hnQ
  have hwc : I.P.w ≤ c := hc ▸ ADet.w_le_cl H
  have hcX : c < 2 ^ c := Nat.lt_two_pow_self
  have hwQ : 2 ^ I.P.w ≤ Q := le_trans (Nat.pow_le_pow_right (by norm_num) hwc) hXQ
  have hellQ : I.P.ell ≤ Q * Q := Nat.mul_le_mul hBQ (by omega)
  have hqQ : q < Q := by rw [hQ]; exact Nat.lt_two_pow_self
  have hQ1 : Q * 2 ≤ Q * Q := Nat.mul_le_mul_left _ hQ2
  have hWY : cF * ADet.cl I + 2 ≤ W := by
    rw [hc, hW, hq]; omega
  have hW8 : 8 ≤ W := by omega
  have hblk : ADet.blkBase I + ADet.nTpl I * ADet.Sz I cF < 2 ^ W := by
    have := ADet.ar_blk Q _ _ _ _ _ hQ2 hwQ hNQ hBQ hellQ hYQ
    unfold ADet.blkBase ADet.tplBase ADet.powBase ADet.invBase ADet.nTpl ADet.Sz
    rw [hpowW]
    exact this
  have hMtot : I.Mtot ≤ (Q * Q + 1) * (Q * Q) := by
    have h1 := ADet.Mtot_le H
    have h2 : ADet.Yb I cF * ADet.Yb I cF ≤ Q * Q := Nat.mul_le_mul hYQ hYQ
    exact le_trans h1 (Nat.mul_le_mul (by omega) h2)
  have hpool : ADet.VB I W + 4096 + 2 ^ 20 * (I.P.d + 2) * (I.P.ell + I.P.B + 2) *
      (I.P.n + I.P.resid + ADet.RSmax I cF + 2) < 2 ^ W := by
    have hVB : ADet.VB I W ≤ I.Mtot + 2 := by
      unfold ADet.VB; have := ADet.wordsOf_le_self W I.Mtot (by omega); omega
    have h1 : I.P.d + 2 ≤ 2 * Q := by omega
    have h2 : I.P.ell + I.P.B + 2 ≤ 2 * (Q * Q) := by omega
    have h3 : I.P.n + I.P.resid + ADet.RSmax I cF + 2 ≤ 8 * Q := by unfold ADet.RSmax; omega
    rw [hpowW]
    exact ADet.ar_pool Q _ _ _ _ _ _ hQ2 hVB hMtot h1 h2 h3
  have hMt : I.Mtot + W ≤ 2 ^ W := by
    rw [hpowW]; exact ADet.ar_mt Q _ _ hQ2 hMtot (by omega)
  have hlen : 1 + I.P.ell * ADet.Yb I cF < 2 ^ W := by
    rw [hpowW]; exact ADet.ar_len Q _ hQ2 (Nat.mul_le_mul hellQ hYQ)
  have hQW : Q * Q ≤ 2 ^ W := by rw [hpowW]; exact ADet.ar_QQ Q hQ2
  have hQQ : Q ≤ Q * Q := Nat.le_mul_of_pos_left Q (by omega)
  refine ⟨?_, ?_, ?_, hW8, ADet.h_mode I cF W, ?_, fun s => ?_, fun i hi => ?_, ?_, ?_,
    fun r => ⟨?_, ?_⟩⟩
  · 
    refine ⟨by omega, ?_, ?_⟩
    · have : Nat.clog 2 I.P.n = c := hc
      omega
    · have hn2 := ADet.n_two H
      have hcL : (c : ℝ) ≤ lg (I.P.n : ℝ) + 1 := by
        rw [← hc]; exact comp_clog_two_le_lg_add_one hn2
      rw [hW, hq]
      exact ADet.ar_width c cF _ (one_le_lg hn2) hcL
  · 
    refine ⟨le_trans (ADet.permLen_le H) (by omega), le_trans (ADet.coeffLen_le H) (by omega),
      ?_, ?_⟩
    · intro a ha
      change a ∈ I.P.n :: (List.ofFn fun s => (I.cspec s).permSizes).flatten at ha
      rcases List.mem_cons.mp ha with h | h
      · rw [h]; omega
      · obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp h
        obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hl
        exact le_trans ((H.cFits s).2.2.1 a hal)
          (Nat.pow_le_pow_right (by norm_num) (by have := ADet.Ws_le H s; omega))
    · intro p hp
      change p ∈ (I.P.d * I.P.B, 2 ^ I.P.w - 1) ::
        (List.ofFn fun s => (I.cspec s).coeffShapes).flatten at hp
      rcases List.mem_cons.mp hp with h | h
      · rw [h]
        have : I.P.d * I.P.B ≤ Q * Q := Nat.mul_le_mul hdQ hBQ
        exact ⟨by omega, by show 2 ^ I.P.w - 1 ≤ 2 ^ W; omega⟩
      · obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp h
        obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hl
        have h1 := (H.cFits s).2.2.2 p hpl
        have h2 : 2 ^ I.Ws s ≤ 2 ^ W :=
          Nat.pow_le_pow_right (by norm_num) (by have := ADet.Ws_le H s; omega)
        exact ⟨le_trans h1.1 h2, le_trans h1.2 h2⟩
  · 
    have := ADet.wordsOf_le_self W I.Mtot (by omega)
    omega
  · 
    rw [ADet.h_VB]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) hpool
  · rw [ADet.tplAt_child I cF W s]; exact ⟨rfl, rfl⟩
  · rw [ADet.tplAt_pin I cF W i hi]; rfl
  · rw [ADet.tplAt_cr I cF W]; rfl
  · rw [ADet.tplAt_cr I cF W]; rfl
  · exact ADet.m2ok I cF W H r _ rfl rfl (seedLink_top I W _ r)
      (fun s k a => env_child_query I W _ r s (I.Ws s) (I.cdet s) k a)
  · exact ADet.room2 I cF W H r _ rfl rfl hW8 hWY hblk hpool hMt hlen
end LinearSetReconciliation327.Main.Z
end


