-- Prove2me | solution 1 for CityFHE.boot_correct
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T23:36:59.698535+00:00
-- url     : https://prove2.me/submissions/d75c039a-1ce9-47c7-ac16-907c78e7c602

import Mathlib
import Definitions.hex_8d.hex_13.Def_CityFHE

-- ===== Basic =====

namespace CityFHE

open Finset

lemma prob_eq_card {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq_card, prob_eq_card, Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (fun w => by simp)

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_congr {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

/-- An event depending only on the first component. -/
lemma prob_fst {W J : Type*} [Fintype W] [Fintype J] (h : IsEmpty J → IsEmpty W)
    (E : W → Prop) : prob (fun p : W × J => E p.1) = prob E := by
  classical
  rcases isEmpty_or_nonempty J with hJ | hJ
  · have := h hJ
    simp [prob_eq_card, Fintype.card_eq_zero]
  · rw [prob_eq_card, prob_eq_card, Fintype.card_prod]
    have hc : (univ.filter (fun p : W × J => E p.1)).card =
        (univ.filter E).card * Fintype.card J := by
      rw [show (univ.filter (fun p : W × J => E p.1)) = (univ.filter E) ×ˢ (univ : Finset J) by
        ext p; simp, Finset.card_product, Finset.card_univ]
    rw [hc]
    have : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
    push_cast
    rw [mul_div_mul_right _ _ this.ne']

/-- Transport an event along `V ≃ W × J` when it only depends on the `W` component. -/
lemma prob_transport {V W J : Type*} [Fintype V] [Fintype W] [Fintype J] (φ : V ≃ W × J)
    (h : IsEmpty J → IsEmpty W) (EV : V → Prop) (EW : W → Prop)
    (hE : ∀ v, EV v ↔ EW (φ v).1) : prob EV = prob EW := by
  rw [← prob_fst h EW, ← prob_equiv φ]
  exact prob_congr _ _ hE

lemma abs_sub_le_three (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  calc |a - d| = |(a - b) + (b - c) + (c - d)| := by ring_nf
    _ ≤ |(a - b) + (b - c)| + |c - d| := abs_add_le _ _
    _ ≤ |a - b| + |b - c| + |c - d| := by gcongr; exact abs_add_le _ _

/-- Telescoping triangle inequality. -/
lemma abs_telescope (f : ℕ → ℝ) (m : ℕ) :
    |f m - f 0| ≤ ∑ t ∈ range m, |f (t + 1) - f t| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc |f (m + 1) - f 0| = |(f (m + 1) - f m) + (f m - f 0)| := by ring_nf
      _ ≤ |f (m + 1) - f m| + |f m - f 0| := abs_add_le _ _
      _ ≤ _ := by linarith

end CityFHE

-- ===== Correct =====

namespace CityFHE

theorem boot_correct (E : HE) (hD : DecCircOK E) (k : (boot E).KC) (hE : EvalOK E k.1)
    {n : ℕ} (C : Circ n) (c : Fin n → E.CT) (x : Fin n → Bool)
    (hc : ∀ i, E.dec (E.keygen k.1).2 (c i) = x i) :
    E.dec (E.keygen k.1).2 (bootEval E ((boot E).pk k) C c) = C.eval x := by
  induction C with
  | inp i => exact hc i
  | nand a b iha ihb =>
    have h := hE (bootEval E ((boot E).pk k) a c) (bootEval E ((boot E).pk k) b c)
      (E.keygen k.1).2 k.2
    have hD' : ∀ c s, (E.decC c).eval s = E.dec s c := hD
    simp only [augC, Circ.eval, hD'] at h
    simp only [bootEval, Circ.eval]
    rw [← iha, ← ihb]
    exact h

theorem lev_correct' (E : HE) (L : ℕ) (hD : DecCircOK E) (k : (lev E L).KC)
    (hE : ∀ j : Fin L, EvalOK E (k.1 j.succ)) {n d : ℕ} (hd : d ≤ L) (C : LCirc n d)
    (c : Fin n → E.CT) (x : Fin n → Bool)
    (hc : ∀ i, E.dec (E.keygen (k.1 0)).2 (c i) = x i) :
    E.dec (E.keygen (k.1 ⟨d, by omega⟩)).2 (levEval E ((lev E L).pk k) C c) = C.eval x := by
  induction C with
  | inp i => exact hc i
  | @nand d a b iha ihb =>
    have hdL : d < L := by omega
    have h := hE ⟨d, hdL⟩ (levEval E ((lev E L).pk k) a c) (levEval E ((lev E L).pk k) b c)
      (E.keygen (k.1 ⟨d, by omega⟩)).2 (k.2 ⟨d, hdL⟩)
    have hD' : ∀ c s, (E.decC c).eval s = E.dec s c := hD
    simp only [augC, Circ.eval, hD'] at h
    simp only [levEval, dif_pos hdL, LCirc.eval]
    rw [← iha (by omega), ← ihb (by omega)]
    exact h

end CityFHE

-- ===== Boot =====

namespace CityFHE

section
variable (E : HE) {k : ℕ} (A : CPAAdv (boot E).PK (boot E).CT k)

/-- Hybrid: encrypted key real or zeros, challenge bit `b`. -/
def bootG (real b : Bool) (w : A.Ω × (E.KC × (Fin E.ℓ → E.RC)) × (Fin k → E.RC)) : Prop :=
  A.guess w.1 ((E.keygen w.2.1.1).1, fun i => E.enc (E.keygen w.2.1.1).1
      (if real then (E.keygen w.2.1.1).2 i else false) (w.2.1.2 i))
    (fun i => E.enc (E.keygen w.2.1.1).1
      ((if b then (A.choose w.1 ((E.keygen w.2.1.1).1, fun i => E.enc (E.keygen w.2.1.1).1
          (if real then (E.keygen w.2.1.1).2 i else false) (w.2.1.2 i))).2
        else (A.choose w.1 ((E.keygen w.2.1.1).1, fun i => E.enc (E.keygen w.2.1.1).1
          (if real then (E.keygen w.2.1.1).2 i else false) (w.2.1.2 i))).1) i) (w.2.2 i))
    = true

lemma boot_real (b : Bool) :
    prob (fun w => cpaOut (boot E) k A b w = true) = prob (bootG E A true b) := by
  apply prob_congr; intro w; rfl

lemma boot_circ (b real : Bool) :
    prob (fun w => circOut E (circRed E A b) real w = true) = prob (bootG E A real b) := by
  symm
  let φ : (A.Ω × (E.KC × (Fin E.ℓ → E.RC)) × (Fin k → E.RC)) ≃
      ((A.Ω × (Fin k → E.RC)) × E.KC × (Fin E.ℓ → E.RC)) :=
    { toFun := fun w => ((w.1, w.2.2), w.2.1.1, w.2.1.2)
      invFun := fun v => (v.1.1, (v.2.1, v.2.2), v.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (prob_congr _ _ (fun w => by cases real <;> rfl)).trans
    (prob_equiv φ (fun v => circOut E (circRed E A b) real v = true))

lemma boot_zero (b : Bool) :
    prob (fun w => cpaOut E.toPKE k (bootRed0 E A) b w = true) = prob (bootG E A false b) := by
  symm
  let φ : (A.Ω × (E.KC × (Fin E.ℓ → E.RC)) × (Fin k → E.RC)) ≃
      ((A.Ω × (Fin E.ℓ → E.RC)) × E.KC × (Fin k → E.RC)) :=
    { toFun := fun w => ((w.1, w.2.1.2), w.2.1.1, w.2.2)
      invFun := fun v => (v.1.1, (v.2.1, v.1.2), v.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (prob_congr _ _ (fun w => by cases b <;> rfl)).trans
    (prob_equiv φ (fun v => cpaOut E.toPKE k (bootRed0 E A) b v = true))

end

theorem boot_cpa' (E : HE) {k : ℕ} (A : CPAAdv (boot E).PK (boot E).CT k) :
    advCPA (boot E) k A ≤
      advCirc E (circRed E A false) + advCirc E (circRed E A true) +
        advCPA E.toPKE k (bootRed0 E A) := by
  unfold advCPA advCirc
  rw [boot_real, boot_real, boot_circ, boot_circ, boot_circ, boot_circ, boot_zero, boot_zero]
  have := abs_sub_le_three (prob (bootG E A true false)) (prob (bootG E A false false))
    (prob (bootG E A false true)) (prob (bootG E A true true))
  rw [abs_sub_comm (prob (bootG E A false true)) (prob (bootG E A true true))] at this
  linarith

end CityFHE

-- ===== Vec =====

namespace CityFHE

open Finset

section
variable (P : PKE) {k : ℕ} (A : CPAAdv P.PK P.CT k)

/-- Hybrid `j`: positions `< j` encrypt `m₁`, the rest `m₀`. -/
def vecH (j : ℕ) (w : A.Ω × P.KC × (Fin k → P.RC)) : Prop :=
  A.guess w.1 (P.pk w.2.1) (fun i => P.enc (P.pk w.2.1)
    ((if (i : ℕ) < j then (A.choose w.1 (P.pk w.2.1)).2 else (A.choose w.1 (P.pk w.2.1)).1) i)
    (w.2.2 i)) = true

lemma vecH_zero : prob (fun w => cpaOut P k A false w = true) = prob (vecH P A 0) := by
  apply prob_congr; intro w; simp [vecH, cpaOut]

lemma vecH_last : prob (fun w => cpaOut P k A true w = true) = prob (vecH P A k) := by
  apply prob_congr; intro w; simp [vecH, cpaOut]

lemma vecH_step (i : Fin k) (b : Bool) :
    prob (fun v => cpaOut P 1 (vecRed P A i) b v = true) =
      prob (vecH P A (if b then (i : ℕ) + 1 else i)) := by
  classical
  let φ : ((A.Ω × (Fin k → P.RC)) × P.KC × (Fin 1 → P.RC)) ≃
      ((A.Ω × P.KC × (Fin k → P.RC)) × (Fin 1 → P.RC)) :=
    { toFun := fun v => ((v.1.1, v.2.1, Function.update v.1.2 i (v.2.2 0)), fun _ => v.1.2 i)
      invFun := fun u => ((u.1.1, Function.update u.1.2.2 i (u.2 0)), u.1.2.1,
        fun _ => u.1.2.2 i)
      left_inv := by
        rintro ⟨⟨ω, r⟩, kc, r1⟩
        simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
        congr 2
        funext x; rw [Subsingleton.elim x 0]
      right_inv := by
        rintro ⟨⟨ω, kc, r⟩, r1⟩
        simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
        congr 1
        funext x; rw [Subsingleton.elim x 0] }
  apply prob_transport φ
  · intro hJ
    have : IsEmpty P.RC := ⟨fun x => hJ.false (fun _ => x)⟩
    exact ⟨fun w => this.false (w.2.2 i)⟩
  · rintro ⟨⟨ω, r⟩, kc, r1⟩
    simp only [cpaOut, vecRed, vecH, φ, Equiv.coe_fn_mk]
    apply Eq.congr_left
    congr 1
    funext j
    rcases lt_trichotomy j i with h | h | h
    · have h' : (j : ℕ) < i := h
      have hne : j ≠ i := ne_of_lt h
      simp only [h, if_true, Function.update_of_ne hne]
      cases b <;> simp [h', show (j : ℕ) < i + 1 by omega]
    · subst h
      simp only [lt_irrefl, if_false, if_true, Function.update_self]
      cases b <;> simp
    · have h' : ¬ (j : ℕ) < i := by have : (i : ℕ) < j := h; omega
      have hne : j ≠ i := ne_of_gt h
      have h2 : ¬ j < i := fun hh => h' hh
      simp only [h2, if_false, hne, Function.update_of_ne hne]
      cases b <;> simp [h', show ¬ (j : ℕ) < i + 1 by have : (i : ℕ) < j := h; omega]

end

theorem vec_hybrid' (P : PKE) {k : ℕ} (A : CPAAdv P.PK P.CT k) :
    advCPA P k A ≤ ∑ i : Fin k, advCPA P 1 (vecRed P A i) := by
  unfold advCPA
  rw [vecH_zero, vecH_last]
  simp only [vecH_step]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [abs_sub_comm]
  refine (abs_telescope (fun j => prob (vecH P A j)) k).trans (le_of_eq ?_)
  rw [Fin.sum_univ_eq_sum_range (fun t => |prob (vecH P A t) - prob (vecH P A (t + 1))|)]
  apply Finset.sum_congr rfl
  intro t _
  rw [abs_sub_comm]

end CityFHE

-- ===== Lev =====

namespace CityFHE

open Finset

section
variable (E : HE) (L : ℕ)

/-- Leveled public key whose `evk_j` is real for `j < t` and encrypts zeros otherwise. -/
def levP (ks : Fin (L + 1) → E.KC) (rs : Fin L → Fin E.ℓ → E.RC) (t : ℕ) :
    (Fin (L + 1) → E.PK) × (Fin L → Fin E.ℓ → E.CT) :=
  (fun j => (E.keygen (ks j)).1, fun j i => E.enc (E.keygen (ks j.succ)).1
    (if (j : ℕ) < t then (E.keygen (ks j.castSucc)).2 i else false) (rs j i))

lemma levP_L (ks : Fin (L + 1) → E.KC) (rs : Fin L → Fin E.ℓ → E.RC) :
    levP E L ks rs L = (lev E L).pk (ks, rs) := by
  simp only [levP, lev, Fin.is_lt, if_true]

lemma levPKHyb_eq (u : Fin (L + 1)) (kc : E.KC) (ks : Fin (L + 1) → E.KC)
    (rs : Fin L → Fin E.ℓ → E.RC) (t : ℕ) (h : ∀ j : Fin L, (j : ℕ) < t → j.castSucc ≠ u) :
    levPKHyb E L u (E.keygen kc).1 ks rs t = levP E L (Function.update ks u kc) rs t := by
  have h1 : Function.update (fun j => (E.keygen (ks j)).1) u (E.keygen kc).1 =
      fun j => (E.keygen (Function.update ks u kc j)).1 := by
    funext j
    by_cases hj : j = u
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp only [levPKHyb, levP, h1]
  congr 1
  funext j i
  congr 1
  by_cases hj : (j : ℕ) < t
  · simp [hj, Function.update_of_ne (h j hj)]
  · simp [hj]

variable {k : ℕ} (A : CPAAdv (lev E L).PK (lev E L).CT k)

/-- Output of `A` on leveled public key `P` with challenge bit `b`. -/
def levOut (b : Bool) (ω : A.Ω) (P : (Fin (L + 1) → E.PK) × (Fin L → Fin E.ℓ → E.CT))
    (rch : Fin k → E.RC) : Bool :=
  A.guess ω P (fun i => E.enc (P.1 0) ((if b then (A.choose ω P).2 else (A.choose ω P).1) i)
    (rch i))

/-- Hybrid `t` with challenge bit `b`. -/
def levH (t : ℕ) (b : Bool) (w : A.Ω × (lev E L).KC × (Fin k → E.RC)) : Prop :=
  levOut E L A b w.1 (levP E L w.2.1.1 w.2.1.2 t) w.2.2 = true

lemma levH_real (b : Bool) :
    prob (fun w => cpaOut (lev E L) k A b w = true) = prob (levH E L A L b) := by
  apply prob_congr; intro w
  simp only [levH, levP_L]
  rfl

lemma levH_zero (b : Bool) :
    prob (fun v => cpaOut E.toPKE k (levRed0 E L A) b v = true) = prob (levH E L A 0 b) := by
  classical
  let φ : ((A.Ω × (Fin (L + 1) → E.KC) × (Fin L → Fin E.ℓ → E.RC)) × E.KC × (Fin k → E.RC)) ≃
      ((A.Ω × ((Fin (L + 1) → E.KC) × (Fin L → Fin E.ℓ → E.RC)) × (Fin k → E.RC)) × E.KC) :=
    { toFun := fun v => ((v.1.1, (Function.update v.1.2.1 0 v.2.1, v.1.2.2), v.2.2), v.1.2.1 0)
      invFun := fun u => ((u.1.1, Function.update u.1.2.1.1 0 u.2, u.1.2.1.2), u.1.2.1.1 0,
        u.1.2.2)
      left_inv := by
        rintro ⟨⟨ω, ks, rs⟩, kc, r⟩
        simp
      right_inv := by
        rintro ⟨⟨ω, ⟨ks, rs⟩, r⟩, kc⟩
        simp }
  apply prob_transport φ
  · intro hJ; exact ⟨fun w => hJ.false (w.2.1.1 0)⟩
  · rintro ⟨⟨ω, ks, rs⟩, kc, r⟩
    have hP := levPKHyb_eq E L 0 kc ks rs 0 (fun j hj => absurd hj (Nat.not_lt_zero _))
    simp only [cpaOut, levRed0, levH, φ, Equiv.coe_fn_mk, HE.toPKE]
    rw [hP]
    have h0 : (levP E L (Function.update ks 0 kc) rs 0).1 0 = (E.keygen kc).1 := by
      simp [levP]
    unfold levOut
    rw [h0]

lemma levH_step (t : Fin L) (b b' : Bool) :
    prob (fun v => cpaOut E.toPKE E.ℓ (levRed E L A t b) b' v = true) =
      prob (levH E L A (if b' then (t : ℕ) else t + 1) b) := by
  classical
  let φ : ((A.Ω × (Fin (L + 1) → E.KC) × (Fin L → Fin E.ℓ → E.RC) × (Fin k → E.RC)) ×
        E.KC × (Fin E.ℓ → E.RC)) ≃
      ((A.Ω × ((Fin (L + 1) → E.KC) × (Fin L → Fin E.ℓ → E.RC)) × (Fin k → E.RC)) ×
        (E.KC × (Fin E.ℓ → E.RC))) :=
    { toFun := fun v => ((v.1.1, (Function.update v.1.2.1 t.succ v.2.1,
          Function.update v.1.2.2.1 t v.2.2), v.1.2.2.2), (v.1.2.1 t.succ, v.1.2.2.1 t))
      invFun := fun u => ((u.1.1, Function.update u.1.2.1.1 t.succ u.2.1,
          Function.update u.1.2.1.2 t u.2.2, u.1.2.2), u.1.2.1.1 t.succ, u.1.2.1.2 t)
      left_inv := by
        rintro ⟨⟨ω, ks, rs, r⟩, kc, r'⟩
        simp
      right_inv := by
        rintro ⟨⟨ω, ⟨ks, rs⟩, r⟩, kc, r'⟩
        simp }
  apply prob_transport φ
  · intro hJ
    exact ⟨fun w => hJ.false (w.2.1.1 t.succ, w.2.1.2 t)⟩
  · rintro ⟨⟨ω, ks, rs, r⟩, kc, r'⟩
    simp only [cpaOut, levRed, levH, φ, Equiv.coe_fn_mk, HE.toPKE]
    have hne : ∀ j : Fin L, (j : ℕ) < t → j.castSucc ≠ t.succ := by
      intro j hj h
      have := congrArg Fin.val h
      simp at this
      omega
    have hP := levPKHyb_eq E L t.succ kc ks rs t hne
    rw [hP]
    have hct : t.castSucc ≠ t.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    -- the reduction's public key equals the hybrid key
    have hkey : ((levP E L (Function.update ks t.succ kc) rs t).1,
        fun j => if j = t then (fun i => E.enc (E.keygen kc).1
          ((if b' then ((E.keygen (ks t.castSucc)).2, fun _ : Fin E.ℓ => false).2
            else ((E.keygen (ks t.castSucc)).2, fun _ : Fin E.ℓ => false).1) i) (r' i))
          else (levP E L (Function.update ks t.succ kc) rs t).2 j) =
        levP E L (Function.update ks t.succ kc) (Function.update rs t r')
          (if b' then (t : ℕ) else t + 1) := by
      simp only [levP]
      congr 1
      funext j i
      by_cases hj : j = t
      · subst hj
        simp only [if_true, Function.update_self, Function.update_of_ne hct]
        cases b' <;> simp
      · simp only [hj, if_false, Function.update_of_ne hj]
        congr 1
        have hj' : (j : ℕ) ≠ t := fun h => hj (Fin.ext h)
        cases b' <;> simp [show ((j : ℕ) < t + 1 ↔ (j : ℕ) < t) by omega]
    rw [← hkey]
    rfl

end

theorem lev_cpa' (E : HE) (L : ℕ) {k : ℕ} (A : CPAAdv (lev E L).PK (lev E L).CT k) :
    advCPA (lev E L) k A ≤
      ∑ t : Fin L, (advCPA E.toPKE E.ℓ (levRed E L A t false) +
          advCPA E.toPKE E.ℓ (levRed E L A t true)) +
        advCPA E.toPKE k (levRed0 E L A) := by
  unfold advCPA
  rw [levH_real, levH_real, levH_zero, levH_zero]
  have e : ∀ (b : Bool) (t : Fin L),
      |prob (fun w => cpaOut E.toPKE E.ℓ (levRed E L A t b) false w = true) -
        prob (fun w => cpaOut E.toPKE E.ℓ (levRed E L A t b) true w = true)| =
      |prob (levH E L A (t + 1) b) - prob (levH E L A t b)| := by
    intro b t; rw [levH_step, levH_step]; simp
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl (fun t _ => e false t),
    Finset.sum_congr rfl (fun t _ => e true t)]
  have hb : ∀ b, |prob (levH E L A L b) - prob (levH E L A 0 b)| ≤
      ∑ t : Fin L, |prob (levH E L A (t + 1) b) - prob (levH E L A t b)| := by
    intro b
    refine (abs_telescope (fun j => prob (levH E L A j b)) L).trans (le_of_eq ?_)
    rw [Fin.sum_univ_eq_sum_range (fun t => |prob (levH E L A (t + 1) b) -
      prob (levH E L A t b)|)]
  have h0 := hb false
  have h1 := hb true
  have := abs_sub_le_three (prob (levH E L A L false)) (prob (levH E L A 0 false))
    (prob (levH E L A 0 true)) (prob (levH E L A L true))
  rw [abs_sub_comm (prob (levH E L A 0 true)) (prob (levH E L A L true))] at this
  linarith

end CityFHE

theorem solution : type_of% @CityFHE.boot_correct := @CityFHE.boot_correct
