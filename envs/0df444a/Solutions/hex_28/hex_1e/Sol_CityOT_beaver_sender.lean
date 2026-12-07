-- Prove2me | solution 1 for CityOT.beaver_sender
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:26:53.776942+00:00
-- url     : https://prove2.me/submissions/b7623e6d-4843-429e-947c-8e843c7974ef

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

open Classical in
theorem prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ w, if E w then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  unfold prob
  congr 1
  rw [Finset.sum_boole]

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

end CityOT

namespace CityOT

theorem prob_bool_prod {Ω : Type*} [Fintype Ω] (E : Bool → Ω → Prop) :
    prob (fun w : Bool × Ω => E w.1 w.2) = (prob (E false) + prob (E true)) / 2 := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool]
  push_cast
  ring

theorem prob_not {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    prob (fun w => ¬ E w) = 1 - prob E := by
  classical
  unfold prob
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc.ne']
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun w => E w)
  rw [Finset.card_univ] at this
  rw [add_comm]
  norm_cast
  convert this using 3
  ext; simp

end CityOT

namespace CityOT

theorem abs_prob_sub_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    |prob E - prob F| ≤ prob (fun w => ¬ (E w ↔ F w)) := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← sub_div, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  by_cases hE : E w <;> by_cases hF : F w <;> simp [hE, hF]

theorem prob_ignore {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun v : α × β => E v.1) = prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.card_prod]
  have hb : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hc : ∀ x : α, (∑ _y : β, if E x then (1 : ℝ) else 0) =
      (Fintype.card β : ℝ) * (if E x then (1 : ℝ) else 0) := by
    intro x; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun x _ => hc x), ← Finset.mul_sum]
  push_cast
  field_simp

open Classical in
theorem prob_le_fiber {α S : Type*} [Fintype α] [Fintype S] (E : α × S → Prop) (c : ℕ)
    (h : ∀ a, ((Finset.univ : Finset S).filter fun s => E (a, s)).card ≤ c) :
    prob E ≤ (c : ℝ) / Fintype.card S := by
  classical
  rw [prob_eq_sum, Fintype.card_prod, Fintype.sum_prod_type]
  have hs : ∀ a, (∑ s : S, if E (a, s) then (1 : ℝ) else 0) =
      (((Finset.univ : Finset S).filter fun s => E (a, s)).card : ℝ) := by
    intro a; rw [Finset.sum_boole]
  simp only [hs]
  have hle : (∑ a : α, (((Finset.univ : Finset S).filter fun s => E (a, s)).card : ℝ)) ≤
      (Fintype.card α : ℝ) * c := by
    calc _ ≤ ∑ _a : α, (c : ℝ) := Finset.sum_le_sum fun a _ => by exact_mod_cast h a
      _ = _ := by simp
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hα | hα
  · rw [hα]; simp only [Nat.cast_zero, zero_mul, div_zero]; positivity
  · rcases Nat.eq_zero_or_pos (Fintype.card S) with hS | hS
    · rw [hS]; simp
    · have hα' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
      have hS' : (0 : ℝ) < Fintype.card S := by exact_mod_cast hS
      push_cast
      rw [div_le_div_iff₀ (by positivity) hS']
      calc _ ≤ (Fintype.card α : ℝ) * c * Fintype.card S := by gcongr
        _ = _ := by ring

end CityOT

namespace CityOT

theorem prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w → F w) :
    prob E ≤ prob F := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun w hw => by simp at hw ⊢; exact h w hw)

end CityOT

namespace CityOT

theorem beaver_correct' {M : Type} [AddCommGroup M] (σ c : Bool) (m r : M × M) :
    beaverOut σ c m r = pick m σ := by
  cases σ <;> cases c <;> simp [beaverOut, beaverZ, beaverE, pick]

theorem beaver_receiver' {M : Type} [AddCommGroup M] [Fintype M] (σ σ' : Bool)
    (A : (M × M) × Bool → Bool) :
    prob (fun w : Bool × (M × M) => A (beaverSView σ w.1 w.2) = true) =
      prob (fun w : Bool × (M × M) => A (beaverSView σ' w.1 w.2) = true) := by
  let e : Bool × (M × M) ≃ Bool × (M × M) :=
    { toFun := fun w => (xor (xor σ σ') w.1, w.2)
      invFun := fun w => (xor (xor σ σ') w.1, w.2)
      left_inv := fun w => by cases σ <;> cases σ' <;> cases w.1 <;> simp
      right_inv := fun w => by cases σ <;> cases σ' <;> cases w.1 <;> simp }
  rw [← prob_equiv e]
  apply prob_congr
  intro w
  obtain ⟨c, r⟩ := w
  cases σ <;> cases σ' <;> cases c <;> simp [e, beaverSView, beaverE]

theorem beaver_sender' {M : Type} [AddCommGroup M] [Fintype M] (σ : Bool) (m m' : M × M)
    (hm : pick m σ = pick m' σ) (A : Bool × M × (M × M) → Bool) :
    prob (fun w : Bool × (M × M) => A (beaverRView σ w.1 m w.2) = true) =
      prob (fun w : Bool × (M × M) => A (beaverRView σ w.1 m' w.2) = true) := by
  set d : M := pick m' (!σ) - pick m (!σ) with hd
  let e : Bool × (M × M) ≃ Bool × (M × M) :=
    { toFun := fun w => (w.1, if w.1 then (w.2.1 + d, w.2.2) else (w.2.1, w.2.2 + d))
      invFun := fun w => (w.1, if w.1 then (w.2.1 - d, w.2.2) else (w.2.1, w.2.2 - d))
      left_inv := fun w => by obtain ⟨c, r⟩ := w; cases c <;> simp
      right_inv := fun w => by obtain ⟨c, r⟩ := w; cases c <;> simp }
  rw [← prob_equiv e]
  apply prob_congr
  intro w
  obtain ⟨c, r⟩ := w
  cases σ <;> cases c <;>
    simp [e, beaverRView, beaverZ, beaverE, pick, d] at hm ⊢ <;>
    (congr 1; simp only [Prod.mk.injEq]; refine ⟨trivial, trivial, ?_, ?_⟩ <;> (try rw [hm]) <;> abel)

end CityOT

namespace CityOT

theorem bxor_cancel {n : ℕ} (a b : Bits n) : bxor (bxor a b) b = a := by
  funext i; simp [bxor]

theorem iknp_q_xor {k m : ℕ} (r : Fin m → Bool) (T : Fin m → Bits k) (s : Bits k) (j : Fin m)
    (b : Bool) : bxor (iknpQ r T s j) (bmask b s) =
      if b = r j then T j else bxor (T j) s := by
  funext i
  unfold iknpQ bxor bmask
  by_cases hb : b = r j
  · subst hb; simp
  · have : b = !r j := by cases b <;> cases h : r j <;> simp_all
    subst this; simp only [hb, if_false]; cases r j <;> cases s i <;> simp

theorem iknp_correct' {k m ℓ : ℕ} (H : Fin m → Bits k → Bits ℓ) (x : Fin m → Bool → Bits ℓ)
    (r : Fin m → Bool) (T : Fin m → Bits k) (s : Bits k) :
    iknpOut H x r T s = fun j => x j (r j) := by
  funext j
  simp only [iknpOut, iknpY, iknp_q_xor, if_true, bxor_cancel]

theorem iknp_receiver' {k m : ℕ} (r r' : Fin m → Bool) (A : Bits k × (Fin m → Bits k) → Bool) :
    prob (fun u : (Fin m → Bits k) × Bits k => A (iknpSView r u.1 u.2) = true) =
      prob (fun u : (Fin m → Bits k) × Bits k => A (iknpSView r' u.1 u.2) = true) := by
  let f : (Fin m → Bits k) × Bits k → (Fin m → Bits k) × Bits k :=
    fun u => (fun j => bxor (bxor (u.1 j) (bmask (r j) u.2)) (bmask (r' j) u.2), u.2)
  let g : (Fin m → Bits k) × Bits k → (Fin m → Bits k) × Bits k :=
    fun u => (fun j => bxor (bxor (u.1 j) (bmask (r' j) u.2)) (bmask (r j) u.2), u.2)
  let e : (Fin m → Bits k) × Bits k ≃ (Fin m → Bits k) × Bits k :=
    { toFun := f, invFun := g
      left_inv := fun u => by
        obtain ⟨T, s⟩ := u
        simp only [f, g, Prod.mk.injEq, and_true]
        funext j i; simp [bxor, bmask]
      right_inv := fun u => by
        obtain ⟨T, s⟩ := u
        simp only [f, g, Prod.mk.injEq, and_true]
        funext j i; simp [bxor, bmask] }
  rw [← prob_equiv e]
  apply prob_congr
  intro u
  obtain ⟨T, s⟩ := u
  show A (iknpSView r (f (T, s)).1 (f (T, s)).2) = true ↔ _
  have : iknpSView r (f (T, s)).1 (f (T, s)).2 = iknpSView r' T s := by
    simp only [f, iknpSView, Prod.mk.injEq, true_and]
    funext j i; simp only [iknpQ, bxor, bmask]
    cases r j <;> cases r' j <;> cases s i <;> cases T j i <;> rfl
  rw [this]

theorem iknp_sender' {k m ℓ : ℕ} (H : Fin m → Bits k → Bits ℓ) (x : Fin m → Bool → Bits ℓ)
    (r : Fin m → Bool) (D : Dist ((Fin m → Bits k) × (Fin m → Bool → Bits ℓ))) :
    advIKNP H x r D = advCR H (ikRed H x r D) := by
  unfold advIKNP advCR
  congr 2
  · apply prob_congr
    intro u
    have : iknpRView H x r u.2.1 u.2.2 = (u.2.1, fun j b =>
        if b = r j then bxor (x j b) (H j (u.2.1 j))
        else bxor (x j b) (H j (bxor (u.2.1 j) u.2.2))) := by
      simp only [iknpRView, Prod.mk.injEq, true_and]
      funext j b
      simp only [iknpY, iknp_q_xor]
      split_ifs <;> rfl
    rw [this]; rfl
  · let e : D.Ω × (Fin m → Bits k) × (Fin m → Bits ℓ) ≃ D.Ω × (Fin m → Bits k) × (Fin m → Bits ℓ) :=
      { toFun := fun w => (w.1, w.2.1, fun j => bxor (x j (!r j)) (w.2.2 j))
        invFun := fun w => (w.1, w.2.1, fun j => bxor (x j (!r j)) (w.2.2 j))
        left_inv := fun w => by
          obtain ⟨a, b, c⟩ := w
          simp only [Prod.mk.injEq, true_and]
          funext j i; simp [bxor]
        right_inv := fun w => by
          obtain ⟨a, b, c⟩ := w
          simp only [Prod.mk.injEq, true_and]
          funext j i; simp [bxor] }
    rw [← prob_equiv e]
    apply prob_congr
    intro w
    obtain ⟨ω, T, U⟩ := w
    show D.run ω (iknpSim H r (fun j => x j (r j)) T (fun j => bxor (x j (!r j)) (U j))) = true ↔
      D.run ω (T, fun j b => if b = r j then bxor (x j b) (H j (T j)) else bxor (x j b) (U j)) = true
    have : iknpSim H r (fun j => x j (r j)) T (fun j => bxor (x j (!r j)) (U j)) =
        (T, fun j b => if b = r j then bxor (x j b) (H j (T j)) else bxor (x j b) (U j)) := by
      simp only [iknpSim, Prod.mk.injEq, true_and]
      funext j b
      by_cases hb : b = r j
      · subst hb; simp
      · have : b = !r j := by cases b <;> cases h : r j <;> simp_all
        subst this; simp [hb]
    rw [this]

end CityOT

namespace CityOT

theorem egl_correct' {X : Type} (P : TDP X) (hP : P.Correct) (σ b₀ b₁ : Bool) (g : P.G)
    (x y' : X) : eglOut P σ b₀ b₁ g x y' = if σ then b₁ else b₀ := by
  cases σ <;> simp [eglOut, eglReply, eglMsg, hP g x]

theorem TDP.f_inv {X : Type} [Finite X] (P : TDP X) (hP : P.Correct) (g : P.G) (y : X) :
    P.f (P.key g) (P.inv (P.td g) y) = y := by
  have hinj : Function.Injective (P.f (P.key g)) := by
    intro a b h
    have := congrArg (P.inv (P.td g)) h
    rwa [hP, hP] at this
  obtain ⟨z, rfl⟩ := Finite.surjective_of_injective hinj y
  rw [hP]

theorem egl_receiver' {X : Type} [Fintype X] (P : TDP X) (hP : P.Correct)
    (A : P.G × (X × X) → Bool) :
    prob (fun u : P.G × X × X => A (eglSView P false u.1 u.2.1 u.2.2) = true) =
      prob (fun u : P.G × X × X => A (eglSView P true u.1 u.2.1 u.2.2) = true) := by
  let e : P.G × X × X ≃ P.G × X × X :=
    { toFun := fun u => (u.1, P.inv (P.td u.1) u.2.2, P.f (P.key u.1) u.2.1)
      invFun := fun u => (u.1, P.inv (P.td u.1) u.2.2, P.f (P.key u.1) u.2.1)
      left_inv := fun u => by
        obtain ⟨g, x, y⟩ := u
        simp [hP g x, TDP.f_inv P hP]
      right_inv := fun u => by
        obtain ⟨g, x, y⟩ := u
        simp [hP g x, TDP.f_inv P hP] }
  rw [← prob_equiv e]
  apply prob_congr
  intro u
  obtain ⟨g, x, y⟩ := u
  simp [e, eglSView, eglMsg, TDP.f_inv P hP]

theorem egl_sender' {X : Type} [Fintype X] [Nonempty X] (P : TDP X) (hP : P.Correct)
    (σ b : Bool) (D : Dist (P.K × X × X × Bool × Bool)) :
    advEGL P σ b D = 2 * advHC P (eglRed P σ b D) := by
  set p : Bool → ℝ := fun c =>
    prob (fun u : D.Ω × P.G × X × X => D.run u.1 (eglRView P σ b c u.2.1 u.2.2.1 u.2.2.2) = true)
    with hp
  have hadv : advEGL P σ b D = |p false - p true| := rfl
  -- reparametrize the hardcore game
  let e : Bool × (D.Ω × P.G × X × X) ≃ (D.Ω × X × Bool) × P.G × X :=
    { toFun := fun v => ((v.2.1, v.2.2.2.1,
          xor v.1 (P.h (P.key v.2.2.1) (P.inv (P.td v.2.2.1) v.2.2.2.2))),
        v.2.2.1, P.inv (P.td v.2.2.1) v.2.2.2.2)
      invFun := fun u => (xor u.1.2.2 (P.h (P.key u.2.1) u.2.2),
        u.1.1, u.2.1, u.1.2.1, P.f (P.key u.2.1) u.2.2)
      left_inv := fun v => by
        obtain ⟨c, ω, g, x, y⟩ := v
        simp [TDP.f_inv P hP]
      right_inv := fun u => by
        obtain ⟨⟨ω, x, c⟩, g, w⟩ := u
        simp [hP g w] }
  have hhc : prob (fun u : (eglRed P σ b D).Ω × P.G × X =>
      (eglRed P σ b D).run u.1 (P.key u.2.1, P.f (P.key u.2.1) u.2.2) =
        P.h (P.key u.2.1) u.2.2) =
      prob (fun v : Bool × (D.Ω × P.G × X × X) =>
        D.run v.2.1 (eglRView P σ b v.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) = v.1) := by
    refine Eq.trans (prob_equiv e (fun u : (D.Ω × X × Bool) × P.G × X =>
      (eglRed P σ b D).run u.1 (P.key u.2.1, P.f (P.key u.2.1) u.2.2) =
        P.h (P.key u.2.1) u.2.2)).symm ?_
    apply prob_congr
    intro v
    obtain ⟨c, ω, g, x, y⟩ := v
    have hv : (P.key g, x, P.f (P.key g) (P.inv (P.td g) y),
        if σ then (xor c (P.h (P.key g) (P.inv (P.td g) y)), xor b (P.h (P.key g) x))
        else (xor b (P.h (P.key g) x), xor c (P.h (P.key g) (P.inv (P.td g) y)))) =
        eglRView P σ b c g x y := by
      cases σ <;> simp [eglRView, eglReply, eglMsg, hP g x, TDP.f_inv P hP]
    simp only [e, eglRed, Equiv.coe_fn_mk]
    rw [hv]
    cases c <;> cases D.run ω (eglRView P σ b _ g x y) <;>
      cases P.h (P.key g) (P.inv (P.td g) y) <;> simp
  have hsplit : prob (fun v : Bool × (D.Ω × P.G × X × X) =>
        D.run v.2.1 (eglRView P σ b v.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) = v.1) =
      (1 - p false + p true) / 2 := by
    rw [prob_bool_prod (fun c (u : D.Ω × P.G × X × X) =>
      D.run u.1 (eglRView P σ b c u.2.1 u.2.2.1 u.2.2.2) = c)]
    have h0 : prob (fun u : D.Ω × P.G × X × X =>
        D.run u.1 (eglRView P σ b false u.2.1 u.2.2.1 u.2.2.2) = false) = 1 - p false := by
      rw [hp, ← prob_not]
      apply prob_congr; intro u; simp
    rw [h0]
  unfold advHC
  rw [hhc, hsplit, hadv]
  rw [show (1 - p false + p true) / 2 - 1 / 2 = (p true - p false) / 2 by ring, abs_div,
    abs_two, abs_sub_comm]
  ring

end CityOT

namespace CityOT

open OComp

theorem OComp.run_congr {Q R α : Type} (O O' : Q → R) (c : OComp Q R α)
    (h : ∀ q ∈ c.queries O, O q = O' q) : c.run O = c.run O' := by
  induction c with
  | ret a => rfl
  | query q k ih =>
    have hq : O q = O' q := h q (by simp [OComp.queries])
    simp only [OComp.run]
    rw [← hq]
    exact ih _ (fun p hp => h p (by simp [OComp.queries, hp]))

section

variable {k m ℓ : ℕ}

/-- Reprogram `H` at the points `(j, t_j ⊕ s)` with `u j`. -/
def patch (H : RO k m ℓ) (t : Fin m → Bits k) (s : Bits k) (u : Fin m → Bits ℓ) : RO k m ℓ :=
  fun j z => if z = bxor (t j) s then u j else H j z

/-- The values of `H` at the points `(j, t_j ⊕ s)`. -/
def pts (H : RO k m ℓ) (t : Fin m → Bits k) (s : Bits k) : Fin m → Bits ℓ :=
  fun j => H j (bxor (t j) s)

theorem pts_patch (H : RO k m ℓ) (t : Fin m → Bits k) (s : Bits k) (u : Fin m → Bits ℓ) :
    pts (patch H t s u) t s = u := by
  funext j; simp [pts, patch]

theorem patch_patch (H : RO k m ℓ) (t : Fin m → Bits k) (s : Bits k) (u v : Fin m → Bits ℓ) :
    patch (patch H t s u) t s v = patch H t s v := by
  funext j z; unfold patch; split_ifs <;> rfl

theorem patch_pts (H : RO k m ℓ) (t : Fin m → Bits k) (s : Bits k) :
    patch H t s (pts H t s) = H := by
  funext j z; unfold patch pts; split_ifs with h
  · rw [h]
  · rfl

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

theorem ro_cr' {q : ℕ}
    (A : ODist (Fin m × Bits k) (Bits ℓ) ((Fin m → Bits k) × (Fin m → Bits ℓ)))
    (hA : A.Bounded q) :
    advCRro A ≤ (q : ℝ) / 2 ^ k := by
  classical
  -- the combined space
  let W := A.Ω × RO k m ℓ × (Fin m → Bits k) × (Fin m → Bits ℓ) × Bits k
  let G1 : W → Prop := fun v =>
    (A.comp v.1 (v.2.2.1, v.2.2.2.1)).run
      (fun p => patch v.2.1 v.2.2.1 v.2.2.2.2 v.2.2.2.1 p.1 p.2) = true
  let G2 : W → Prop := fun v =>
    (A.comp v.1 (v.2.2.1, v.2.2.2.1)).run (fun p => v.2.1 p.1 p.2) = true
  -- real side
  let φ : W ≃ (A.Ω × RO k m ℓ × (Fin m → Bits k) × Bits k) × (Fin m → Bits ℓ) :=
    { toFun := fun v => ((v.1, patch v.2.1 v.2.2.1 v.2.2.2.2 v.2.2.2.1, v.2.2.1, v.2.2.2.2),
        pts v.2.1 v.2.2.1 v.2.2.2.2)
      invFun := fun w => (w.1.1, patch w.1.2.1 w.1.2.2.1 w.1.2.2.2 w.2, w.1.2.2.1,
        pts w.1.2.1 w.1.2.2.1 w.1.2.2.2, w.1.2.2.2)
      left_inv := fun v => by
        obtain ⟨ω, H, t, u, s⟩ := v
        simp [patch_patch, patch_pts, pts_patch]
      right_inv := fun w => by
        obtain ⟨⟨ω, H, t, s⟩, u⟩ := w
        simp [patch_patch, patch_pts, pts_patch] }
  have hreal : prob (fun w : A.Ω × RO k m ℓ × (Fin m → Bits k) × Bits k =>
      (A.comp w.1 (w.2.2.1, fun j => w.2.1 j (bxor (w.2.2.1 j) w.2.2.2))).run
        (fun p => w.2.1 p.1 p.2) = true) = prob G1 := by
    rw [← prob_ignore (β := Fin m → Bits ℓ), ← prob_equiv φ]
    apply prob_congr
    intro v
    obtain ⟨ω, H, t, u, s⟩ := v
    show (A.comp ω (t, pts (patch H t s u) t s)).run _ = true ↔ _
    rw [pts_patch]
    exact Iff.rfl
  -- ideal side
  let ψ : W ≃ (A.Ω × RO k m ℓ × (Fin m → Bits k) × (Fin m → Bits ℓ)) × Bits k :=
    { toFun := fun v => ((v.1, v.2.1, v.2.2.1, v.2.2.2.1), v.2.2.2.2)
      invFun := fun w => (w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2, w.2)
      left_inv := fun v => rfl
      right_inv := fun w => rfl }
  have hideal : prob (fun w : A.Ω × RO k m ℓ × (Fin m → Bits k) × (Fin m → Bits ℓ) =>
      (A.comp w.1 (w.2.2.1, w.2.2.2)).run (fun p => w.2.1 p.1 p.2) = true) = prob G2 := by
    rw [← prob_ignore (β := Bits k), ← prob_equiv ψ]
    rfl
  -- bad event
  let Bad : (A.Ω × RO k m ℓ × (Fin m → Bits k) × (Fin m → Bits ℓ)) × Bits k → Prop :=
    fun w => ∃ p ∈ (A.comp w.1.1 (w.1.2.2.1, w.1.2.2.2)).queries (fun p => w.1.2.1 p.1 p.2),
      w.2 = bxor (w.1.2.2.1 p.1) p.2
  have hbad : ∀ v : W, ¬ (G1 v ↔ G2 v) → Bad (ψ v) := by
    intro v hv
    obtain ⟨ω, H, t, u, s⟩ := v
    by_contra hnb
    apply hv
    have hc := OComp.run_congr (fun p : Fin m × Bits k => H p.1 p.2)
      (fun p => patch H t s u p.1 p.2) (A.comp ω (t, u)) (by
        intro p hp
        simp only [patch]
        rw [if_neg]
        intro heq
        apply hnb
        refine ⟨p, hp, ?_⟩
        show s = bxor (t p.1) p.2
        rw [heq]; funext i; simp [bxor])
    show (A.comp ω (t, u)).run (fun p => patch H t s u p.1 p.2) = true ↔
      (A.comp ω (t, u)).run (fun p => H p.1 p.2) = true
    rw [hc]
  have hfib : ∀ a : A.Ω × RO k m ℓ × (Fin m → Bits k) × (Fin m → Bits ℓ),
      ((Finset.univ : Finset (Bits k)).filter fun s => Bad (a, s)).card ≤ q := by
    intro a
    obtain ⟨ω, H, t, u⟩ := a
    let L := (A.comp ω (t, u)).queries (fun p => H p.1 p.2)
    calc _ ≤ (L.map fun p => bxor (t p.1) p.2).toFinset.card := by
          apply Finset.card_le_card
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad] at hs
          obtain ⟨p, hp, rfl⟩ := hs
          simp only [List.mem_toFinset, List.mem_map]
          exact ⟨p, hp, rfl⟩
      _ ≤ (L.map fun p => bxor (t p.1) p.2).length := List.toFinset_card_le _
      _ ≤ q := by rw [List.length_map]; exact hA ω (t, u) _
  unfold advCRro
  rw [hreal, hideal]
  calc _ ≤ prob (fun v : W => ¬ (G1 v ↔ G2 v)) := abs_prob_sub_le _ _
    _ ≤ prob (fun v : W => Bad (ψ v)) := prob_mono hbad
    _ = prob Bad := prob_equiv ψ Bad
    _ ≤ (q : ℝ) / Fintype.card (Bits k) := prob_le_fiber Bad q (fun a => by convert hfib a)
    _ = (q : ℝ) / 2 ^ k := by rw [card_bits]; push_cast; rfl

end

end CityOT

namespace CityOT

theorem run_queryAll {Q R α : Type} (O : Q → R) :
    ∀ (n : ℕ) (qs : Fin n → Q) (c : (Fin n → R) → OComp Q R α),
      (queryAll n qs c).run O = (c (fun i => O (qs i))).run O
  | 0, qs, c => by
    simp only [queryAll]; congr 2; funext i; exact i.elim0
  | n + 1, qs, c => by
    simp only [queryAll, OComp.run]
    rw [run_queryAll O n]
    congr 2
    funext i
    refine Fin.cases rfl (fun i => rfl) i

theorem queries_queryAll_length {Q R α : Type} (O : Q → R) :
    ∀ (n : ℕ) (qs : Fin n → Q) (c : (Fin n → R) → OComp Q R α),
      ((queryAll n qs c).queries O).length = n + ((c (fun i => O (qs i))).queries O).length
  | 0, qs, c => by
    simp only [queryAll, zero_add]; congr 3; funext i; exact i.elim0
  | n + 1, qs, c => by
    simp only [queryAll, OComp.queries, List.length_cons]
    rw [queries_queryAll_length O n]
    have : (Fin.cons (O (qs 0)) fun i : Fin n => O (qs i.succ) : Fin (n + 1) → R) =
        fun i => O (qs i) := by
      funext i; refine Fin.cases rfl (fun i => rfl) i
    rw [this]; omega

variable {k m ℓ : ℕ}

theorem ikRedRO_bounded {q : ℕ} (x : Fin m → Bool → Bits ℓ) (r : Fin m → Bool)
    (D : ODist (Fin m × Bits k) (Bits ℓ) ((Fin m → Bits k) × (Fin m → Bool → Bits ℓ)))
    (hD : D.Bounded q) : (ikRedRO x r D).Bounded (q + m) := by
  intro ω z O
  show ((queryAll m _ _).queries O).length ≤ q + m
  rw [queries_queryAll_length]
  have := hD ω (z.1, fun j b =>
    if b = r j then bxor (x j b) ((fun i => O (i, z.1 i)) j) else bxor (x j b) (z.2 j)) O
  omega

theorem iknp_ro_eq (x : Fin m → Bool → Bits ℓ) (r : Fin m → Bool)
    (D : ODist (Fin m × Bits k) (Bits ℓ) ((Fin m → Bits k) × (Fin m → Bool → Bits ℓ))) :
    advIKNPro x r D = advCRro (ikRedRO x r D) := by
  unfold advIKNPro advCRro
  congr 2
  · apply prob_congr
    intro u
    obtain ⟨ω, H, T, s⟩ := u
    show _ ↔ (queryAll m _ _).run _ = true
    rw [run_queryAll]
    have : iknpRView H x r T s = (T, fun j b =>
        if b = r j then bxor (x j b) (H j (T j))
        else bxor (x j b) (H j (bxor (T j) s))) := by
      simp only [iknpRView, Prod.mk.injEq, true_and]
      funext j b
      simp only [iknpY, iknp_q_xor]
      split_ifs <;> rfl
    rw [this]
  · let e : D.Ω × RO k m ℓ × (Fin m → Bits k) × (Fin m → Bits ℓ) ≃
        D.Ω × RO k m ℓ × (Fin m → Bits k) × (Fin m → Bits ℓ) :=
      { toFun := fun w => (w.1, w.2.1, w.2.2.1, fun j => bxor (x j (!r j)) (w.2.2.2 j))
        invFun := fun w => (w.1, w.2.1, w.2.2.1, fun j => bxor (x j (!r j)) (w.2.2.2 j))
        left_inv := fun w => by
          obtain ⟨a, H, b, c⟩ := w
          simp only [Prod.mk.injEq, true_and]
          funext j i; simp [bxor]
        right_inv := fun w => by
          obtain ⟨a, H, b, c⟩ := w
          simp only [Prod.mk.injEq, true_and]
          funext j i; simp [bxor] }
    refine Eq.trans (prob_equiv e (fun u : D.Ω × RO k m ℓ × (Fin m → Bits k) × (Fin m → Bits ℓ) =>
      (D.comp u.1 (iknpSim u.2.1 r (fun j => x j (r j)) u.2.2.1 u.2.2.2)).run
        (fun p => u.2.1 p.1 p.2) = true)).symm ?_
    apply prob_congr
    intro w
    obtain ⟨ω, H, T, U⟩ := w
    show _ ↔ (queryAll m _ _).run _ = true
    rw [run_queryAll]
    have : iknpSim H r (fun j => x j (r j)) T (fun j => bxor (x j (!r j)) (U j)) =
        (T, fun j b => if b = r j then bxor (x j b) (H j (T j)) else bxor (x j b) (U j)) := by
      simp only [iknpSim, Prod.mk.injEq, true_and]
      funext j b
      by_cases hb : b = r j
      · subst hb; simp
      · have : b = !r j := by cases b <;> cases h : r j <;> simp_all
        subst this; simp [hb]
    simp only [e, Equiv.coe_fn_mk]
    rw [this]

theorem iknp_ro' {q : ℕ} (x : Fin m → Bool → Bits ℓ) (r : Fin m → Bool)
    (D : ODist (Fin m × Bits k) (Bits ℓ) ((Fin m → Bits k) × (Fin m → Bool → Bits ℓ)))
    (hD : D.Bounded q) :
    advIKNPro x r D ≤ ((q + m : ℕ) : ℝ) / 2 ^ k := by
  rw [iknp_ro_eq]
  exact ro_cr' _ (ikRedRO_bounded x r D hD)

end CityOT

open CityOT in
theorem solution {M : Type} [AddCommGroup M] [Fintype M] (σ : Bool) (m m' : M × M)
    (hm : pick m σ = pick m' σ) (A : Bool × M × (M × M) → Bool) :
    prob (fun w : Bool × (M × M) => A (beaverRView σ w.1 m w.2) = true) =
      prob (fun w : Bool × (M × M) => A (beaverRView σ w.1 m' w.2) = true) := by
  apply CityOT.beaver_sender' <;> assumption
