-- Prove2me | solution 1 for CityOAEP.oaep_cpa_pd
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:44.206373+00:00
-- url     : https://prove2.me/submissions/ee9c0ddd-3f54-4b31-9917-e2fb5bb11a2e

import Mathlib
import Definitions.hex_67.hex_5e.Def_CityOAEP

namespace CityOAEP
namespace Sol

/-! ## Averages -/

noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem prob_eq_avg {X : Type*} [Fintype X] (E : X → Prop) [DecidablePred E] :
    prob E = avg (fun x => if E x then (1:ℝ) else 0) := by
  classical
  unfold prob avg
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext; simp

theorem avg_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul, div_div,
    mul_comm (Fintype.card Y : ℝ)]

theorem avg_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

theorem avg_congr {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g := by
  unfold avg; simp [h]

theorem avg_mono {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem avg_nonneg {X : Type*} [Fintype X] {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  unfold avg; exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem avg_add {X : Type*} [Fintype X] (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

theorem avg_sub {X : Type*} [Fintype X] (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg; rw [Finset.sum_sub_distrib, sub_div]

theorem avg_mul_const {X : Type*} [Fintype X] (f : X → ℝ) (c : ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

theorem avg_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem avg_const_le {X : Type*} [Fintype X] (c : ℝ) (hc : 0 ≤ c) : avg (fun _ : X => c) ≤ c := by
  rcases isEmpty_or_nonempty X with h | h
  · unfold avg; simp [hc]
  · rw [avg_const]

theorem abs_avg_sub_le {X : Type*} [Fintype X] (f g : X → ℝ) :
    |avg f - avg g| ≤ avg (fun x => |f x - g x|) := by
  rw [← avg_sub]
  unfold avg
  rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ Fintype.card X)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem avg_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp e f]

/-- Swapping the value of a function at one point with an extra uniform coin. -/
theorem avg_update_swap {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] (x0 : X)
    (Ψ : (X → Y) → Y → ℝ) :
    avg (fun G : X → Y => avg (fun g : Y => Ψ (Function.update G x0 g) (G x0))) =
      avg (fun G : X → Y => avg (fun g : Y => Ψ G g)) := by
  rw [← avg_prod (fun p : (X → Y) × Y => Ψ (Function.update p.1 x0 p.2) (p.1 x0)),
    ← avg_prod (fun p : (X → Y) × Y => Ψ p.1 p.2)]
  have hinv : Function.Involutive (fun p : (X → Y) × Y => (Function.update p.1 x0 p.2, p.1 x0)) := by
    intro p; ext x
    · by_cases hx : x = x0
      · subst hx; simp
      · simp [Function.update_of_ne hx]
    · simp
  exact avg_equiv hinv.toPerm (fun p => Ψ p.1 p.2)

theorem avg_update {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [Nonempty Y] (x0 : X)
    (f : (X → Y) → ℝ) :
    avg (fun G : X → Y => avg (fun g : Y => f (Function.update G x0 g))) = avg f := by
  rw [avg_update_swap x0 (fun G _ => f G)]
  exact avg_congr fun G => avg_const _

/-! ## Oracle runs -/

theorem run_query {Q A α S : Type} (O : S → Q → A × S) (q : Q) (k : A → OComp Q A α) (s : S) :
    OComp.run O (.query q k) s = OComp.run O (k (O s q).1) (O s q).2 := rfl

theorem run_ret {Q A α S : Type} (O : S → Q → A × S) (a : α) (s : S) :
    OComp.run O (.ret a) s = (a, s) := rfl

theorem run_inv {Q A α S : Type} (O : S → Q → A × S) (I : S → Prop)
    (hI : ∀ s q, I s → I (O s q).2) (c : OComp Q A α) (s : S) (hs : I s) :
    I (OComp.run O c s).2 := by
  induction c generalizing s with
  | ret a => exact hs
  | query q k ih => rw [run_query]; exact ih _ _ (hI s q hs)

theorem run_rel {Q A α S S' : Type} (O : S → Q → A × S) (O' : S' → Q → A × S')
    (Rel : S → S' → Prop)
    (hR : ∀ s s' q, Rel s s' → (O s q).1 = (O' s' q).1 ∧ Rel (O s q).2 (O' s' q).2)
    (c : OComp Q A α) (s : S) (s' : S') (hs : Rel s s') :
    (OComp.run O c s).1 = (OComp.run O' c s').1 ∧ Rel (OComp.run O c s).2 (OComp.run O' c s').2 := by
  induction c generalizing s s' with
  | ret a => exact ⟨rfl, hs⟩
  | query q k ih =>
    rw [run_query, run_query, (hR s s' q hs).1]
    exact ih _ _ _ (hR s s' q hs).2

theorem run_until_bad {Q A α S : Type} (O O' : S → Q → A × S) (B : S → Prop)
    (hm : ∀ s q, B s → B (O s q).2) (hm' : ∀ s q, B s → B (O' s q).2)
    (hag : ∀ s q, ¬ B s → O s q = O' s q ∨ (B (O s q).2 ∧ B (O' s q).2))
    (c : OComp Q A α) (s : S) :
    (B (OComp.run O c s).2 ↔ B (OComp.run O' c s).2) ∧
      (¬ B (OComp.run O c s).2 → OComp.run O c s = OComp.run O' c s) := by
  induction c generalizing s with
  | ret a => exact ⟨Iff.rfl, fun _ => rfl⟩
  | query q k ih =>
    rw [run_query, run_query]
    by_cases hB : B s
    · have h1 := run_inv O B hm (k (O s q).1) _ (hm s q hB)
      have h2 := run_inv O' B hm' (k (O' s q).1) _ (hm' s q hB)
      exact ⟨iff_of_true h1 h2, fun h => absurd h1 h⟩
    · rcases hag s q hB with h | ⟨h1, h2⟩
      · rw [h]; exact ih _ _
      · have h1' := run_inv O B hm (k (O s q).1) _ h1
        have h2' := run_inv O' B hm' (k (O' s q).1) _ h2
        exact ⟨iff_of_true h1' h2', fun h => absurd h1' h⟩

end Sol
end CityOAEP

namespace CityOAEP
namespace Sol
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

structure HSt (M Z R : Type) where
  ch : Option (Dom M Z R)
  ng : ℕ
  nh : ℕ
  nd : ℕ
  gl : List R
  hl : List (M × Z)

def HSt.init : HSt M Z R := ⟨none, 0, 0, 0, [], []⟩

/-- Hybrid OAEP oracle: challenge answered by `chf`, decryption by `decf`, logs kept. -/
def hybO (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (chf : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) :
    HSt M Z R → Qry M Z R → Ans M Z R × HSt M Z R
  | st, .chal m₀ m₁ =>
    match st.ch with
    | none => (.ct (some (chf m₀ m₁)), { st with ch := some (chf m₀ m₁) })
    | some _ => (.ct none, st)
  | st, .g r =>
    if st.ng < qG then (.gv (G r), { st with ng := st.ng + 1, gl := st.gl ++ [r] })
    else (.gv 0, st)
  | st, .h s =>
    if st.nh < qH then (.hv (H s), { st with nh := st.nh + 1, hl := st.hl ++ [s] })
    else (.hv 0, st)
  | st, .dec y =>
    if st.nd < qD then (.pt (decf st y), { st with nd := st.nd + 1 }) else (.pt none, st)

theorem hybO_qD0 (G : R → M × Z) (H : M × Z → R) (qG qH : ℕ) (chf : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) :
    hybO G H qG qH 0 chf decf = hybO G H qG qH 0 chf (fun _ _ => none) := by
  funext st q; cases q <;> simp [hybO]

theorem hybO_gl_mono (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (chf : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) (r : R) (st : HSt M Z R) (q : Qry M Z R)
    (h : r ∈ st.gl) : r ∈ (hybO G H qG qH qD chf decf st q).2.gl := by
  cases q with
  | chal m₀ m₁ => cases hc : st.ch <;> simp [hybO, hc, h]
  | g r' => simp only [hybO]; split_ifs <;> simp [h]
  | h s => simp only [hybO]; split_ifs <;> simp [h]
  | dec y => simp only [hybO]; split_ifs <;> simp [h]

theorem hybO_hl_mono (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (chf : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) (s : M × Z) (st : HSt M Z R) (q : Qry M Z R)
    (h : s ∈ st.hl) : s ∈ (hybO G H qG qH qD chf decf st q).2.hl := by
  cases q with
  | chal m₀ m₁ => cases hc : st.ch <;> simp [hybO, hc, h]
  | g r' => simp only [hybO]; split_ifs <;> simp [h]
  | h s' => simp only [hybO]; split_ifs <;> simp [h]
  | dec y => simp only [hybO]; split_ifs <;> simp [h]

theorem hyb_len (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (chf : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) {α : Type} (c : OComp (Qry M Z R) (Ans M Z R) α) :
    (OComp.run (hybO G H qG qH qD chf decf) c HSt.init).2.gl.length ≤ qG ∧
    (OComp.run (hybO G H qG qH qD chf decf) c HSt.init).2.hl.length ≤ qH := by
  have := run_inv (hybO G H qG qH qD chf decf)
    (fun st => st.gl.length = st.ng ∧ st.ng ≤ qG ∧ st.hl.length = st.nh ∧ st.nh ≤ qH)
    (by
      rintro st q ⟨h1, h2, h3, h4⟩
      cases q with
      | chal m₀ m₁ => cases hc : st.ch <;> simp [hybO, hc, h1, h2, h3, h4]
      | g r' => simp only [hybO]; split_ifs <;> simp [h1, h2, h3, h4] <;> omega
      | h s' => simp only [hybO]; split_ifs <;> simp [h1, h2, h3, h4] <;> omega
      | dec y => simp only [hybO]; split_ifs <;> simp [h1, h2, h3, h4])
    c HSt.init (by simp [HSt.init])
  exact ⟨this.1 ▸ this.2.1, this.2.2.1 ▸ this.2.2.2⟩

/-- The real OAEP game is the hybrid with the real challenge and decryption. -/
theorem real_eq_hyb (F : TDP (Dom M Z R)) (qG qH qD : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) (b : Bool)
    (w : A.Ω × F.KC × R × (R → M × Z) × (M × Z → R)) :
    oaepOut F qG qH qD A b w =
      (OComp.run (hybO w.2.2.2.1 w.2.2.2.2 qG qH qD
        (fun m₀ m₁ => oaepEnc F w.2.2.2.1 w.2.2.2.2 (F.keygen w.2.1).1 (if b then m₁ else m₀) w.2.2.1)
        (fun st y => if st.ch = some y then none else oaepDec F w.2.2.2.1 w.2.2.2.2 (F.keygen w.2.1).2 y))
        (A.comp w.1 (F.keygen w.2.1).1) HSt.init).1 := by
  unfold oaepOut
  refine (run_rel _ _ (fun (gs : GSt (Dom M Z R)) (hs : HSt M Z R) =>
    gs.ch = hs.ch ∧ gs.ng = hs.ng ∧ gs.nh = hs.nh ∧ gs.nd = hs.nd) ?_ _ _ _ ?_).1
  · rintro gs hs q ⟨h1, h2, h3, h4⟩
    cases q with
    | chal m₀ m₁ =>
      cases hc : gs.ch with
      | none => rw [h1] at hc; simp [oaepO, hybO, hc, ← h1, h2, h3, h4]; simp [h1, hc]
      | some v => rw [h1] at hc; simp [oaepO, hybO, hc, ← h1, h2, h3, h4]; simp [h1, hc, h2, h3, h4]
    | g r => simp only [oaepO, hybO, h2]; split_ifs <;> simp [h1, h2, h3, h4]
    | h s => simp only [oaepO, hybO, h3]; split_ifs <;> simp [h1, h2, h3, h4]
    | dec y => simp only [oaepO, hybO, h4, h1]; split_ifs <;> simp [h1, h2, h3, h4]
  · simp [HSt.init]

/-- The OAEP simulator is the hybrid with challenge `y` and the extractor as decryption. -/
theorem sim_eq_hyb (F : TDP (Dom M Z R)) (qG qH qD : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) (ω : A.Ω) (G : R → M × Z) (H : M × Z → R)
    (pk : F.PK) (y : Dom M Z R) :
    (oaepSimRun F qG qH qD A ω G H pk y).gl =
      (OComp.run (hybO G H qG qH qD (fun _ _ => y)
        (fun st y' => if st.ch = some y' then none else oaepExt F pk G H st.gl st.hl y'))
        (A.comp ω pk) HSt.init).2.gl ∧
    (oaepSimRun F qG qH qD A ω G H pk y).hl =
      (OComp.run (hybO G H qG qH qD (fun _ _ => y)
        (fun st y' => if st.ch = some y' then none else oaepExt F pk G H st.gl st.hl y'))
        (A.comp ω pk) HSt.init).2.hl := by
  have := (run_rel (oaepSimO F pk G H qG qH qD y) (hybO G H qG qH qD (fun _ _ => y)
        (fun st y' => if st.ch = some y' then none else oaepExt F pk G H st.gl st.hl y'))
    (fun (ss : SSt M Z R) (hs : HSt M Z R) =>
      ss.issued = hs.ch.isSome ∧ (hs.ch = none ∨ hs.ch = some y) ∧ ss.ng = hs.ng ∧
        ss.nh = hs.nh ∧ ss.nd = hs.nd ∧ ss.gl = hs.gl ∧ ss.hl = hs.hl) ?_
    (A.comp ω pk) {} HSt.init ?_).2
  · exact ⟨this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩
  · rintro ss hs q ⟨h1, h2, h3, h4, h5, h6, h7⟩
    cases q with
    | chal m₀ m₁ =>
      rcases h2 with h2 | h2
      · have hi : ss.issued = false := by rw [h1, h2]; rfl
        simp [oaepSimO, hybO, hi, h2, h3, h4, h5, h6, h7]
      · have hi : ss.issued = true := by rw [h1, h2]; rfl
        simp [oaepSimO, hybO, hi, h2, h3, h4, h5, h6, h7]
    | g r => simp only [oaepSimO, hybO, h3]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6, h7]
    | h s => simp only [oaepSimO, hybO, h4]; split_ifs <;> simp [h1, h2, h3, h4, h5, h6, h7]
    | dec y' =>
      simp only [oaepSimO, hybO, h5]
      have hiff : (ss.issued = true ∧ y' = y) ↔ hs.ch = some y' := by
        rcases h2 with h2 | h2
        · rw [h1, h2]; simp
        · rw [h1, h2]; simp [eq_comm]
      split_ifs <;> simp_all
  · simp [HSt.init]

theorem hyb_issued (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ) (chf chf' : M → M → Dom M Z R)
    (decf : HSt M Z R → Dom M Z R → Option M) {α : Type} (c : OComp (Qry M Z R) (Ans M Z R) α)
    (st : HSt M Z R) (hst : st.ch ≠ none) :
    OComp.run (hybO G H qG qH qD chf decf) c st = OComp.run (hybO G H qG qH qD chf' decf) c st := by
  induction c generalizing st with
  | ret a => rfl
  | query q k ih =>
    rw [run_query, run_query]
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hst
    have hq : hybO G H qG qH qD chf decf st q = hybO G H qG qH qD chf' decf st q := by
      cases q <;> simp [hybO, hv]
    rw [hq]
    apply ih
    cases q with
    | chal m₀ m₁ => simp [hybO, hv]
    | g r => simp only [hybO]; split_ifs <;> simp [hv]
    | h s => simp only [hybO]; split_ifs <;> simp [hv]
    | dec y => simp only [hybO]; split_ifs <;> simp [hv]

/-- The single challenge answer can be re-parametrized by a bijection depending on `(m₀, m₁)`. -/
theorem hyb_single {X X' : Type} [Fintype X] [Fintype X'] (G : R → M × Z) (H : M × Z → R)
    (qG qH qD : ℕ) (decf : HSt M Z R → Dom M Z R → Option M)
    (chf : X → M → M → Dom M Z R) (chf' : X' → M → M → Dom M Z R) (e : M → M → X ≃ X')
    (he : ∀ m₀ m₁ x, chf x m₀ m₁ = chf' (e m₀ m₁ x) m₀ m₁) {α : Type}
    (Φ : α × HSt M Z R → ℝ) (c : OComp (Qry M Z R) (Ans M Z R) α) (st : HSt M Z R)
    (hst : st.ch = none) :
    avg (fun x => Φ (OComp.run (hybO G H qG qH qD (chf x) decf) c st)) =
      avg (fun x' => Φ (OComp.run (hybO G H qG qH qD (chf' x') decf) c st)) := by
  induction c generalizing st with
  | ret a =>
    simp only [run_ret]
    unfold avg
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_congr (e 0 0)]
  | query q k ih =>
    simp only [run_query]
    cases q with
    | chal m₀ m₁ =>
      simp only [hybO, hst]
      let Ψ : Dom M Z R → ℝ := fun v => Φ (OComp.run (hybO G H qG qH qD (fun _ _ => v) decf)
        (k (.ct (some v))) { st with ch := some v })
      have h1 : ∀ x, Φ (OComp.run (hybO G H qG qH qD (chf x) decf) (k (.ct (some (chf x m₀ m₁))))
          { st with ch := some (chf x m₀ m₁) }) = Ψ (chf x m₀ m₁) := by
        intro x; simp only [Ψ]; rw [hyb_issued]; simp
      have h2 : ∀ x', Φ (OComp.run (hybO G H qG qH qD (chf' x') decf) (k (.ct (some (chf' x' m₀ m₁))))
          { st with ch := some (chf' x' m₀ m₁) }) = Ψ (chf' x' m₀ m₁) := by
        intro x; simp only [Ψ]; rw [hyb_issued]; simp
      rw [avg_congr h1, avg_congr h2]
      simp only [he]
      exact avg_equiv (e m₀ m₁) (fun x' => Ψ (chf' x' m₀ m₁))
    | g r => simp only [hybO]; split_ifs <;> exact ih _ _ (by simpa using hst)
    | h s => simp only [hybO]; split_ifs <;> exact ih _ _ (by simpa using hst)
    | dec y => simp only [hybO]; split_ifs <;> exact ih _ _ (by simpa using hst)

theorem hyb_gswap_agree (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ)
    (chf : M → M → Dom M Z R) (decf : HSt M Z R → Dom M Z R → Option M) (rs : R) (g : M × Z)
    (st : HSt M Z R) (q : Qry M Z R) (hB : rs ∉ st.gl) :
    hybO (Function.update G rs g) H qG qH qD chf decf st q = hybO G H qG qH qD chf decf st q ∨
      (rs ∈ (hybO (Function.update G rs g) H qG qH qD chf decf st q).2.gl ∧
        rs ∈ (hybO G H qG qH qD chf decf st q).2.gl) := by
  cases q with
  | g r =>
    simp only [hybO]
    split_ifs with h
    · by_cases hr : r = rs
      · subst hr; right; simp
      · left; simp [Function.update_of_ne hr]
    · left; rfl
  | chal m₀ m₁ => left; rfl
  | h s => left; rfl
  | dec y => left; rfl

theorem hyb_hswap_agree (G : R → M × Z) (H : M × Z → R) (qG qH qD : ℕ)
    (chf : M → M → Dom M Z R) (decf : HSt M Z R → Dom M Z R → Option M) (s0 : M × Z) (h0 : R)
    (st : HSt M Z R) (q : Qry M Z R) (hB : s0 ∉ st.hl) :
    hybO G (Function.update H s0 h0) qG qH qD chf decf st q = hybO G H qG qH qD chf decf st q ∨
      (s0 ∈ (hybO G (Function.update H s0 h0) qG qH qD chf decf st q).2.hl ∧
        s0 ∈ (hybO G H qG qH qD chf decf st q).2.hl) := by
  cases q with
  | h s =>
    simp only [hybO]
    split_ifs with h
    · by_cases hr : s = s0
      · subst hr; right; simp
      · left; simp [Function.update_of_ne hr]
    · left; rfl
  | chal m₀ m₁ => left; rfl
  | g r => left; rfl
  | dec y => left; rfl

end
end Sol
end CityOAEP

namespace CityOAEP
namespace Sol
set_option linter.unusedSectionVars false

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

def nodec : HSt M Z R → Dom M Z R → Option M := fun _ _ => none

noncomputable def bi (b : Bool) : ℝ := if b = true then 1 else 0

noncomputable def indP (p : Prop) : ℝ := by classical exact if p then 1 else 0

theorem indP_nonneg (p : Prop) : 0 ≤ indP p := by unfold indP; split_ifs <;> norm_num
theorem indP_le_one (p : Prop) : indP p ≤ 1 := by unfold indP; split_ifs <;> norm_num
theorem bi_nonneg (b : Bool) : 0 ≤ bi b := by unfold bi; split_ifs <;> norm_num
theorem indP_mono {p q : Prop} (h : p → q) : indP p ≤ indP q := by
  unfold indP; split_ifs <;> simp_all
theorem indP_or_le (p q : Prop) : indP (p ∨ q) ≤ indP p + indP q := by
  unfold indP; split_ifs <;> simp_all
theorem indP_le_split (p q : Prop) : indP p ≤ indP (p ∧ q) + indP (p ∧ ¬ q) := by
  unfold indP; split_ifs <;> simp_all

theorem avg_mem_le (L : List R) (q : ℕ) (hL : L.length ≤ q) :
    avg (fun r : R => indP (r ∈ L)) ≤ q / Fintype.card R := by
  classical
  have h2 : ∀ x : R, indP (x ∈ L) = if x ∈ L.toFinset then (1:ℝ) else 0 := by
    intro x; unfold indP; split_ifs <;> simp_all
  have h1 : (∑ x : R, if x ∈ L.toFinset then (1:ℝ) else 0) = ∑ x ∈ L.toFinset, (1:ℝ) := by
    rw [← Finset.sum_filter]
    congr 1
    ext; simp
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_congr rfl (fun x _ => h2 x), h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (List.toFinset_card_le L).trans hL

variable (F : TDP (Dom M Z R)) (qG qH : ℕ)

/-- The hybrid run with no decryption queries. -/
def runH (G : R → M × Z) (H : M × Z → R) (chf : M → M → Dom M Z R)
    (c : OComp (Qry M Z R) (Ans M Z R) Bool) : Bool × HSt M Z R :=
  OComp.run (hybO G H qG qH 0 chf nodec) c HSt.init

/-- Challenge of game 2: `f(pk, (s, rs + H s))`, independent of the messages. -/
def ch2 (pk : F.PK) (H : M × Z → R) (rs : R) (s : M × Z) : M → M → Dom M Z R :=
  fun _ _ => F.eval pk (s, rs + H s)

def mb (b : Bool) (m₀ m₁ : M) : M := if b then m₁ else m₀

theorem stepG (pk : F.PK) (c : OComp (Qry M Z R) (Ans M Z R) Bool) (rs : R) (H : M × Z → R)
    (b : Bool) :
    |avg (fun G => bi (runH qG qH G H (fun m₀ m₁ => oaepEnc F G H pk (mb b m₀ m₁) rs) c).1) -
      avg (fun G => avg (fun s => bi (runH qG qH G H (ch2 F pk H rs s) c).1))| ≤
    avg (fun G => avg (fun s => indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl))) := by
  let ch1 : M × Z → M → M → Dom M Z R := fun g m₀ m₁ =>
    F.eval pk (((mb b m₀ m₁, 0) + g), rs + H ((mb b m₀ m₁, 0) + g))
  have hupd : ∀ G g, (fun m₀ m₁ => oaepEnc F (Function.update G rs g) H pk (mb b m₀ m₁) rs) =
      ch1 g := by
    intro G g; funext m₀ m₁; simp [oaepEnc, oaepPad, ch1]
  have he : ∀ m₀ m₁ g, ch1 g m₀ m₁ = ch2 F pk H rs ((Equiv.addLeft ((mb b m₀ m₁, (0 : Z)))) g) m₀ m₁ := by
    intro m₀ m₁ g; simp [ch1, ch2]
  -- single-use reparametrization
  have hs1 : ∀ G, avg (fun g => bi (runH qG qH G H (ch1 g) c).1) =
      avg (fun s => bi (runH qG qH G H (ch2 F pk H rs s) c).1) := fun G =>
    hyb_single G H qG qH 0 nodec ch1 (ch2 F pk H rs) (fun m₀ m₁ => Equiv.addLeft ((mb b m₀ m₁, 0)))
      he (fun p => bi p.1) c HSt.init rfl
  have hs2 : ∀ G, avg (fun g => indP (rs ∈ (runH qG qH G H (ch1 g) c).2.gl)) =
      avg (fun s => indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl)) := fun G =>
    hyb_single G H qG qH 0 nodec ch1 (ch2 F pk H rs) (fun m₀ m₁ => Equiv.addLeft ((mb b m₀ m₁, 0)))
      he (fun p => indP (rs ∈ p.2.gl)) c HSt.init rfl
  -- until bad
  have hub : ∀ G g, |bi (runH qG qH (Function.update G rs g) H (ch1 g) c).1 -
      bi (runH qG qH G H (ch1 g) c).1| ≤ indP (rs ∈ (runH qG qH G H (ch1 g) c).2.gl) := by
    intro G g
    have := run_until_bad (hybO (Function.update G rs g) H qG qH 0 (ch1 g) nodec)
      (hybO G H qG qH 0 (ch1 g) nodec) (fun st => rs ∈ st.gl)
      (fun st q h => hybO_gl_mono _ _ _ _ _ _ _ _ st q h)
      (fun st q h => hybO_gl_mono _ _ _ _ _ _ _ _ st q h)
      (fun st q h => hyb_gswap_agree G H qG qH 0 (ch1 g) nodec rs g st q h) c HSt.init
    unfold runH
    by_cases hB : rs ∈ (OComp.run (hybO G H qG qH 0 (ch1 g) nodec) c HSt.init).2.gl
    · have : indP (rs ∈ (OComp.run (hybO G H qG qH 0 (ch1 g) nodec) c HSt.init).2.gl) = 1 := by
        unfold indP; simp [hB]
      rw [this]
      unfold bi; split_ifs <;> norm_num
    · have hB' : rs ∉ (OComp.run (hybO (Function.update G rs g) H qG qH 0 (ch1 g) nodec) c
          HSt.init).2.gl := fun h => hB (this.1.mp h)
      rw [this.2 hB']; simp [indP_nonneg]
  calc |avg (fun G => bi (runH qG qH G H (fun m₀ m₁ => oaepEnc F G H pk (mb b m₀ m₁) rs) c).1) -
        avg (fun G => avg (fun s => bi (runH qG qH G H (ch2 F pk H rs s) c).1))|
      = |avg (fun G => avg (fun g => bi (runH qG qH (Function.update G rs g) H (ch1 g) c).1)) -
          avg (fun G => avg (fun g => bi (runH qG qH G H (ch1 g) c).1))| := by
        rw [← avg_update rs (fun G => bi (runH qG qH G H
          (fun m₀ m₁ => oaepEnc F G H pk (mb b m₀ m₁) rs) c).1)]
        simp only [hupd, hs1]
    _ ≤ avg (fun G => |avg (fun g => bi (runH qG qH (Function.update G rs g) H (ch1 g) c).1) -
          avg (fun g => bi (runH qG qH G H (ch1 g) c).1)|) := abs_avg_sub_le _ _
    _ ≤ avg (fun G => avg (fun g => indP (rs ∈ (runH qG qH G H (ch1 g) c).2.gl))) :=
        avg_mono fun G => (abs_avg_sub_le _ _).trans (avg_mono fun g => hub G g)
    _ = _ := by simp only [hs2]

def ch3 (pk : F.PK) (s : M × Z) (t : R) : M → M → Dom M Z R := fun _ _ => F.eval pk (s, t)

theorem avg_le_const {X : Type*} [Fintype X] {f : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, f x ≤ c) :
    avg f ≤ c := (avg_mono h).trans (avg_const_le c hc)

theorem avg4_swap {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => avg (fun d => f a b c d)))) =
      avg (fun c => avg (fun d => avg (fun a => avg (fun b => f a b c d)))) := by
  calc _ = avg (fun a => avg (fun c => avg (fun b => avg (fun d => f a b c d)))) :=
        avg_congr fun a => avg_comm _
    _ = avg (fun a => avg (fun c => avg (fun d => avg (fun b => f a b c d)))) :=
        avg_congr fun a => avg_congr fun c => avg_comm _
    _ = avg (fun c => avg (fun a => avg (fun d => avg (fun b => f a b c d)))) := avg_comm _
    _ = _ := avg_congr fun c => avg_comm _

theorem avg4_rot {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => avg (fun d => f a b c d)))) =
      avg (fun b => avg (fun c => avg (fun d => avg (fun a => f a b c d)))) := by
  calc _ = avg (fun b => avg (fun a => avg (fun c => avg (fun d => f a b c d)))) := avg_comm _
    _ = avg (fun b => avg (fun c => avg (fun a => avg (fun d => f a b c d)))) :=
        avg_congr fun b => avg_comm _
    _ = _ := avg_congr fun b => avg_congr fun c => avg_comm _

theorem stepH (pk : F.PK) (c : OComp (Qry M Z R) (Ans M Z R) Bool) :
    avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
        s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))))) ≤ qG / Fintype.card R := by
  have hq : (0:ℝ) ≤ qG / Fintype.card R := by positivity
  rw [avg4_swap]
  refine avg_le_const hq fun G => avg_le_const hq fun s => ?_
  -- now: avg_rs avg_H f ≤ qG/|R|
  have h1 : ∀ rs : R, avg (fun H : M × Z → R =>
      indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
        s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl)) ≤
      avg (fun H : M × Z → R => avg (fun h : R =>
        indP (rs ∈ (runH qG qH G H (ch3 F pk s (rs + h)) c).2.gl))) := by
    intro rs
    rw [← avg_update s (fun H : M × Z → R =>
      indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
        s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))]
    refine avg_mono fun H => avg_mono fun h => ?_
    have hch : ch2 F pk (Function.update H s h) rs s = ch3 F pk s (rs + h) := by
      funext m₀ m₁; simp [ch2, ch3]
    rw [hch]
    have := run_until_bad (hybO G (Function.update H s h) qG qH 0 (ch3 F pk s (rs + h)) nodec)
      (hybO G H qG qH 0 (ch3 F pk s (rs + h)) nodec) (fun st => s ∈ st.hl)
      (fun st q hh => hybO_hl_mono _ _ _ _ _ _ _ _ st q hh)
      (fun st q hh => hybO_hl_mono _ _ _ _ _ _ _ _ st q hh)
      (fun st q hh => hyb_hswap_agree G H qG qH 0 _ nodec s h st q hh) c HSt.init
    unfold runH
    apply indP_mono
    rintro ⟨hr, hs⟩
    rw [this.2 hs] at hr
    exact hr
  calc avg (fun rs : R => avg (fun H : M × Z → R =>
        indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
          s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl)))
      ≤ avg (fun rs : R => avg (fun H : M × Z → R => avg (fun h : R =>
          indP (rs ∈ (runH qG qH G H (ch3 F pk s (rs + h)) c).2.gl)))) := avg_mono h1
    _ = avg (fun H : M × Z → R => avg (fun rs : R => avg (fun h : R =>
          indP (rs ∈ (runH qG qH G H (ch3 F pk s (rs + h)) c).2.gl)))) := avg_comm _
    _ = avg (fun H : M × Z → R => avg (fun rs : R => avg (fun t : R =>
          indP (rs ∈ (runH qG qH G H (ch3 F pk s t) c).2.gl)))) :=
        avg_congr fun H => avg_congr fun rs =>
          avg_equiv (Equiv.addLeft rs) (fun t => indP (rs ∈ (runH qG qH G H (ch3 F pk s t) c).2.gl))
    _ = avg (fun H : M × Z → R => avg (fun t : R => avg (fun rs : R =>
          indP (rs ∈ (runH qG qH G H (ch3 F pk s t) c).2.gl)))) :=
        avg_congr fun H => avg_comm _
    _ ≤ qG / Fintype.card R := avg_le_const hq fun H => avg_le_const hq fun t =>
          avg_mem_le _ qG (hyb_len G H qG qH 0 _ nodec c).1

end

theorem ite_eq_indP {p : Prop} [Decidable p] : (if p then (1:ℝ) else 0) = indP p := by
  unfold indP; by_cases h : p <;> simp [h]

theorem avg_prod3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A × B × C → ℝ) :
    avg f = avg (fun a => avg (fun b => avg (fun c => f (a, b, c)))) := by
  rw [avg_prod]; exact avg_congr fun a => by rw [avg_prod]

theorem avg_prod5 {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    (f : A × B × C × D × E → ℝ) :
    avg f = avg (fun a => avg (fun b => avg (fun c => avg (fun d => avg (fun e =>
      f (a, b, c, d, e)))))) := by
  rw [avg_prod]; refine avg_congr fun a => ?_
  rw [avg_prod]; refine avg_congr fun b => ?_
  rw [avg_prod]; refine avg_congr fun c => ?_
  rw [avg_prod]

theorem avg3_rev {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => f a b c))) =
      avg (fun c => avg (fun b => avg (fun a => f a b c))) := by
  calc _ = avg (fun a => avg (fun c => avg (fun b => f a b c))) := avg_congr fun a => avg_comm _
    _ = avg (fun c => avg (fun a => avg (fun b => f a b c))) := avg_comm _
    _ = _ := avg_congr fun c => avg_comm _

theorem abs_avg4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f g : A → B → C → D → ℝ) :
    |avg (fun a => avg (fun b => avg (fun c => avg (fun d => f a b c d)))) -
      avg (fun a => avg (fun b => avg (fun c => avg (fun d => g a b c d))))| ≤
    avg (fun a => avg (fun b => avg (fun c => avg (fun d => |f a b c d - g a b c d|)))) :=
  (abs_avg_sub_le _ _).trans (avg_mono fun a => (abs_avg_sub_le _ _).trans (avg_mono fun b =>
    (abs_avg_sub_le _ _).trans (avg_mono fun c => abs_avg_sub_le _ _)))

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

/-- The CPA game probability as a nested average, with the game-2 bad event bounded. -/
theorem cpa_core (F : TDP (Dom M Z R)) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOAEP F qG qH 0 A ≤ 2 * avg (fun ω : A.Ω => avg (fun kc : F.KC =>
      avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
        indP (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.gl))))))) := by
  have hP : ∀ b, prob (fun w => oaepOut F qG qH 0 A b w = true) =
      avg (fun ω : A.Ω => avg (fun kc : F.KC => avg (fun rs : R => avg (fun H : M × Z → R =>
        avg (fun G : R → M × Z => bi (runH qG qH G H
          (fun m₀ m₁ => oaepEnc F G H (F.keygen kc).1 (mb b m₀ m₁) rs)
          (A.comp ω (F.keygen kc).1)).1))))) := by
    intro b
    rw [prob_eq_avg, avg_prod5]
    refine avg_congr fun ω => avg_congr fun kc => avg_congr fun rs => ?_
    rw [avg_comm]
    refine avg_congr fun H => avg_congr fun G => ?_
    rw [real_eq_hyb, hybO_qD0]
    rfl
  unfold advOAEP
  rw [hP, hP]
  refine (abs_avg4 _ _).trans ?_
  rw [← avg_mul_const]
  refine avg_mono fun ω => ?_
  rw [← avg_mul_const]
  refine avg_mono fun kc => ?_
  rw [← avg_mul_const]
  refine avg_mono fun rs => ?_
  rw [← avg_mul_const]
  refine avg_mono fun H => ?_
  have h0 := stepG F qG qH (F.keygen kc).1 (A.comp ω (F.keygen kc).1) rs H false
  have h1 := stepG F qG qH (F.keygen kc).1 (A.comp ω (F.keygen kc).1) rs H true
  rw [abs_sub_comm] at h1
  calc _ ≤ _ := abs_sub_le _ (avg (fun G => avg (fun s =>
          bi (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).1))) _
    _ ≤ _ := add_le_add h0 h1
    _ = _ := by ring

end

section
variable {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
  [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]

theorem avg4_add {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f g : A → B → C → D → ℝ) :
    avg (fun a => avg (fun b => avg (fun c => avg (fun d => f a b c d + g a b c d)))) =
      avg (fun a => avg (fun b => avg (fun c => avg (fun d => f a b c d)))) +
      avg (fun a => avg (fun b => avg (fun c => avg (fun d => g a b c d)))) := by
  rw [← avg_add]; refine avg_congr fun a => ?_
  rw [← avg_add]; refine avg_congr fun b => ?_
  rw [← avg_add]; refine avg_congr fun c => ?_
  rw [← avg_add]

theorem spdow_eq (F : TDP (Dom M Z R)) (qG qH : ℕ) (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advSPDOW F qH (pdRed F qG qH 0 A) = avg (fun ω : A.Ω => avg (fun kc : F.KC =>
      avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
        indP (s ∈ (runH qG qH G H (ch3 F (F.keygen kc).1 s t) (A.comp ω (F.keygen kc).1)).2.hl))))))) := by
  unfold advSPDOW
  rw [prob_eq_avg, avg_prod3]
  erw [avg_prod3]
  refine avg_congr fun ω => ?_
  rw [avg3_rev]
  refine avg_congr fun kc => avg_congr fun H => avg_congr fun G => ?_
  rw [avg_prod]
  refine avg_congr fun s => avg_congr fun t => ?_
  rw [ite_eq_indP]
  congr 1
  show (s ∈ List.take qH (oaepSimRun F qG qH 0 A ω G H _ _).hl) = _
  rw [(sim_eq_hyb F qG qH 0 A ω G H _ _).2, hybO_qD0]
  have hl := (hyb_len G H qG qH 0 (ch3 F (F.keygen kc).1 s t) nodec (A.comp ω (F.keygen kc).1)).2
  show (s ∈ List.take qH (OComp.run (hybO G H qG qH 0 (ch3 F (F.keygen kc).1 s t) nodec)
    (A.comp ω (F.keygen kc).1) HSt.init).2.hl) = _
  rw [List.take_of_length_le hl]
  rfl

theorem avg_add_const_le {X : Type*} [Fintype X] (f : X → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    avg (fun x => f x + c) ≤ avg f + c := by
  rw [avg_add]; linarith [avg_const_le (X := X) c hc]

theorem key_pd (F : TDP (Dom M Z R)) (qG qH : ℕ) (pk : F.PK) (c : OComp (Qry M Z R) (Ans M Z R) Bool) :
    avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl))))) ≤
    avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
      indP (s ∈ (runH qG qH G H (ch3 F pk s t) c).2.hl))))) + qG / Fintype.card R := by
  have hsplit : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl))))) ≤
      avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
        indP (s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl) +
        indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
          s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))))) := by
    refine avg_mono fun rs => avg_mono fun H => avg_mono fun G => avg_mono fun s => ?_
    have e1 := indP_le_split (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl)
      (s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl)
    have e2 := indP_mono (p := rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
      s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl)
      (q := s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl) And.right
    linarith
  rw [avg4_add (fun rs H G s => indP (s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))
    (fun rs H G s => indP (rs ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.gl ∧
          s ∉ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))] at hsplit
  have h2 := stepH F qG qH pk c
  have h1 : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))))) =
      avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
        indP (s ∈ (runH qG qH G H (ch3 F pk s t) c).2.hl))))) := by
    rw [avg4_rot (fun rs H G s => indP (s ∈ (runH qG qH G H (ch2 F pk H rs s) c).2.hl))]
    refine avg_congr fun H => avg_congr fun G => avg_congr fun s => ?_
    exact avg_equiv (Equiv.addRight (H s))
      (fun t => indP (s ∈ (runH qG qH G H (ch3 F pk s t) c).2.hl))
  linarith

theorem sol_oaep_cpa_pd (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOAEP F qG qH 0 A ≤
      2 * advSPDOW F qH (pdRed F qG qH 0 A) + 2 * (qG : ℝ) / Fintype.card R := by
  refine (cpa_core F qG qH A).trans ?_
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [spdow_eq]
  have hq : (0:ℝ) ≤ qG / Fintype.card R := by positivity
  refine (avg_mono fun ω => avg_mono fun kc =>
    key_pd F qG qH (F.keygen kc).1 (A.comp ω (F.keygen kc).1)).trans ?_
  exact (avg_mono fun ω => avg_add_const_le _ _ hq).trans (avg_add_const_le _ _ hq)
theorem ow_eq (F : TDP (Dom M Z R)) (qG qH : ℕ) (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOW F (owRed F qG qH 0 A) = avg (fun ω : A.Ω => avg (fun kc : F.KC =>
      avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
        indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, t)) =
          (s, t)))))))) := by
  unfold advOW
  rw [prob_eq_avg, avg_prod3]
  erw [avg_prod3]
  refine avg_congr fun ω => ?_
  rw [avg3_rev]
  refine avg_congr fun kc => avg_congr fun H => avg_congr fun G => ?_
  rw [avg_prod]
  refine avg_congr fun s => avg_congr fun t => ?_
  rw [ite_eq_indP]

theorem owRed_succ (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) (ω : A.Ω) (kc : F.KC) (G : R → M × Z)
    (H : M × Z → R) (rs : R) (s : M × Z)
    (h : rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.gl ∧
      s ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.hl) :
    (owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1
      (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s) := by
  have hinj : ∀ a b, F.eval (F.keygen kc).1 a = F.eval (F.keygen kc).1 b → a = b := by
    intro a b hab
    rw [← hF kc a, ← hF kc b, hab]
  have hsim := sim_eq_hyb F qG qH 0 A ω G H (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, rs + H s))
  rw [hybO_qD0] at hsim
  show ((((pairs (oaepSimRun F qG qH 0 A ω G H _ _).gl (oaepSimRun F qG qH 0 A ω G H _ _).hl).find?
      _).map _).getD _) = _
  rw [hsim.1, hsim.2]
  have hmem : (rs, s) ∈ pairs (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.gl (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.hl := by
    simp only [pairs, List.mem_flatMap, List.mem_map]
    exact ⟨rs, h.1, s, h.2, rfl⟩
  set L := pairs (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.gl (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.hl with hL
  show ((L.find? (fun p => decide (F.eval (F.keygen kc).1 (p.2, p.1 + H p.2) =
      F.eval (F.keygen kc).1 (s, rs + H s)))).map (fun p => (p.2, p.1 + H p.2))).getD _ = _
  cases hf : L.find? (fun p => decide (F.eval (F.keygen kc).1 (p.2, p.1 + H p.2) =
      F.eval (F.keygen kc).1 (s, rs + H s))) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (hf _ hmem) (by simp)
  | some p =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    simp only [Option.map_some, Option.getD_some]
    exact hinj _ _ this

theorem key_ow (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) (ω : A.Ω) (kc : F.KC) :
    avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.gl))))) ≤
    avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
      indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, t)) =
          (s, t)))))) + qG / Fintype.card R := by
  have hsplit : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.gl))))) ≤
      avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
        indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1
          (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s)) +
        indP (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.gl ∧
          s ∉ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.hl))))) := by
    refine avg_mono fun rs => avg_mono fun H => avg_mono fun G => avg_mono fun s => ?_
    have e1 := indP_le_split (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.gl)
      (s ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.hl)
    have e2 := indP_mono (owRed_succ F hF qG qH A ω kc G H rs s)
    linarith
  rw [avg4_add (fun rs H G s => indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1
          (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s)))
    (fun rs H G s => indP (rs ∈ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s)
      (A.comp ω (F.keygen kc).1)).2.gl ∧
          s ∉ (runH qG qH G H (ch2 F (F.keygen kc).1 H rs s) (A.comp ω (F.keygen kc).1)).2.hl))] at hsplit
  have h2 := stepH F qG qH (F.keygen kc).1 (A.comp ω (F.keygen kc).1)
  have h1 : avg (fun rs : R => avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z =>
      indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1
          (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s)))))) =
      avg (fun H : M × Z → R => avg (fun G : R → M × Z => avg (fun s : M × Z => avg (fun t : R =>
        indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, t)) =
          (s, t)))))) := by
    rw [avg4_rot (fun rs H G s => indP ((owRed F qG qH 0 A).run (ω, G, H) (F.keygen kc).1
          (F.eval (F.keygen kc).1 (s, rs + H s)) = (s, rs + H s)))]
    refine avg_congr fun H => avg_congr fun G => avg_congr fun s => ?_
    exact avg_equiv (Equiv.addRight (H s)) (fun t => indP ((owRed F qG qH 0 A).run (ω, G, H)
      (F.keygen kc).1 (F.eval (F.keygen kc).1 (s, t)) = (s, t)))
  linarith

theorem sol_oaep_cpa (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOAEP F qG qH 0 A ≤
      2 * advOW F (owRed F qG qH 0 A) + 2 * (qG : ℝ) / Fintype.card R := by
  refine (cpa_core F qG qH A).trans ?_
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [ow_eq]
  have hq : (0:ℝ) ≤ qG / Fintype.card R := by positivity
  refine (avg_mono fun ω => avg_mono fun kc => key_ow F hF qG qH A ω kc).trans ?_
  exact (avg_mono fun ω => avg_add_const_le _ _ hq).trans (avg_add_const_le _ _ hq)

end
end Sol
end CityOAEP

open CityOAEP in
theorem solution {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (qG qH : ℕ)
    (A : OAdv F.PK (Qry M Z R) (Ans M Z R) Bool) :
    advOAEP F qG qH 0 A ≤
      2 * advSPDOW F qH (pdRed F qG qH 0 A) + 2 * (qG : ℝ) / Fintype.card R := by
  exact CityOAEP.Sol.sol_oaep_cpa_pd F hF qG qH A
