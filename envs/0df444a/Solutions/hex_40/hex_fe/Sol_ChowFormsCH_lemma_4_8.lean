-- Prove2me | solution 1 for ChowFormsCH.lemma_4_8
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T15:21:25.403229+00:00
-- url     : https://prove2.me/submissions/170403cd-b38b-4ecc-be5d-e7380f411449

import Mathlib
import Definitions.hex_9b.hex_59.Def_ChowFormsCH_comps
import Definitions.hex_cf.hex_1a.Def_ChowFormsCH_affDegree
import Definitions.hex_fd.hex_0e.Def_ChowFormsCH_affTrace
import Definitions.hex_80.hex_91.Def_ChowFormsCH_IsPrimitiveY1
import Definitions.hex_f6.hex_ae.Def_ChowFormsCH_IsSqfPart

set_option autoImplicit false

open ChowFormsCH

set_option linter.constructorNameAsVariable false

namespace Cnt40

instance fact2003 : Fact (Nat.Prime 2003) := ⟨by norm_num⟩

abbrev F := ZMod 2003

irreducible_def Bp : Finset F := Finset.univ.erase 0

lemma card_Bp : Bp.card = 2002 := by
  rw [Bp_def, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

lemma mem_Bp {x : F} : x ∈ Bp ↔ x ≠ 0 := by
  rw [Bp_def]; simp

irreducible_def V3 : Finset (Fin 3 → F) := Fintype.piFinset (fun _ => Bp)

lemma card_V3 : V3.card = 2002 ^ 3 := by
  rw [V3_def]; simp [Fintype.card_piFinset, card_Bp]

lemma mem_V3 {m : Fin 3 → F} : m ∈ V3 ↔ ∀ i, m i ≠ 0 := by
  rw [V3_def]; simp [Fintype.mem_piFinset, mem_Bp]

def dot (a b : Fin 3 → F) : F := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def k0 (a b : Fin 3 → F) : F := a 1 * b 2 - a 2 * b 1
def k1 (a b : Fin 3 → F) : F := a 2 * b 0 - a 0 * b 2
def k2 (a b : Fin 3 → F) : F := a 0 * b 1 - a 1 * b 0

def Xv (u v : F) : Fin 3 → F := ![1, u, v]

lemma dot_Xv (m : Fin 3 → F) (u v : F) : dot m (Xv u v) = m 0 + m 1 * u + m 2 * v := by
  simp [dot, Xv]

lemma fin3_ext {a b : Fin 3 → F} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  funext i; fin_cases i <;> assumption

/-- Pairs `(a, b) ∈ Bp²` with `a + b u = 0` number at most `2002`. -/
lemma card_lin_zero (u : F) :
    ((Bp ×ˢ Bp).filter (fun ab : F × F => ab.1 + ab.2 * u = 0)).card ≤ 2002 := by
  rw [← card_Bp]
  apply Finset.card_le_card_of_injOn (fun ab => ab.2)
  · intro ab hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab
    exact Finset.mem_coe.2 hab.1.2
  · intro ab hab ab' hab' h
    simp only [Finset.mem_coe, Finset.mem_filter] at hab hab'
    have h' : ab.2 = ab'.2 := h
    have e1 := hab.2
    have e2 := hab'.2
    rw [h'] at e1
    exact Prod.ext (by linear_combination e1 - e2) h'

lemma card_perp (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) :
    2002 * 2001 ≤ (V3.filter (fun m => dot m (Xv u v) = 0)).card := by
  have h1 := card_lin_zero u
  have h2 := Finset.card_filter_add_card_filter_not (s := Bp ×ˢ Bp)
    (fun ab : F × F => ab.1 + ab.2 * u = 0)
  rw [Finset.card_product, card_Bp] at h2
  have h3 : ((Bp ×ˢ Bp).filter (fun ab : F × F => ¬ (ab.1 + ab.2 * u = 0))).card ≤
      (V3.filter (fun m => dot m (Xv u v) = 0)).card := by
    apply Finset.card_le_card_of_injOn
      (fun ab : F × F => (![ab.1, ab.2, -(ab.1 + ab.2 * u) / v] : Fin 3 → F))
    · intro ab hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_Bp] at hab
      simp only [Finset.mem_coe, Finset.mem_filter, mem_V3, dot_Xv]
      refine ⟨?_, ?_⟩
      · intro i
        fin_cases i
        · simpa using hab.1.1
        · simpa using hab.1.2
        · have : -(ab.1 + ab.2 * u) / v ≠ 0 := div_ne_zero (neg_ne_zero.2 hab.2) hv
          simpa using this
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        first
        | (rw [div_mul_cancel₀ _ hv]; ring)
        | (field_simp; ring)
        | field_simp
    · intro ab _ ab' _ h
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      simp at e0 e1
      exact Prod.ext e0 e1
  omega

/-- For `m0 ⊥ X` with `m0 0 ≠ 0`, the `m1 ⊥ X` with `k0 m0 m1 = 0` number at most `2002`. -/
lemma card_par (u v : F) (m0 : Fin 3 → F) (hm0 : dot m0 (Xv u v) = 0) (hm00 : m0 0 ≠ 0) :
    (V3.filter (fun m1 => dot m1 (Xv u v) = 0 ∧ k0 m0 m1 = 0)).card ≤ 2002 := by
  rw [← card_Bp]
  apply Finset.card_le_card_of_injOn (fun m1 => m1 0)
  · intro m1 hm1
    simp only [Finset.mem_coe, Finset.mem_filter, mem_V3] at hm1
    exact Finset.mem_coe.2 (mem_Bp.2 (hm1.1 0))
  · intro m1 hm1 m1' hm1' h
    simp only [Finset.mem_coe, Finset.mem_filter, mem_V3, dot_Xv, k0] at hm1 hm1'
    rw [dot_Xv] at hm0
    have h' : m1 0 = m1' 0 := h
    obtain ⟨_, ha, hk⟩ := hm1
    obtain ⟨_, ha', hk'⟩ := hm1'
    have i1 : m1 1 * m0 0 = m1 0 * m0 1 := by
      linear_combination m1 1 * hm0 - m0 1 * ha + v * hk
    have i1' : m1' 1 * m0 0 = m1' 0 * m0 1 := by
      linear_combination m1' 1 * hm0 - m0 1 * ha' + v * hk'
    have i2 : m1 2 * m0 0 = m1 0 * m0 2 := by
      linear_combination m1 2 * hm0 - m0 2 * ha - u * hk
    have i2' : m1' 2 * m0 0 = m1' 0 * m0 2 := by
      linear_combination m1' 2 * hm0 - m0 2 * ha' - u * hk'
    refine fin3_ext h' ?_ ?_
    · apply mul_right_cancel₀ hm00
      rw [i1, i1', h']
    · apply mul_right_cancel₀ hm00
      rw [i2, i2', h']

lemma card_good (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) (m0 : Fin 3 → F)
    (hm0 : dot m0 (Xv u v) = 0) (hm00 : m0 0 ≠ 0) :
    2002 * 2001 - 2002 ≤ (V3.filter (fun m1 => dot m1 (Xv u v) = 0 ∧ ¬ k0 m0 m1 = 0)).card := by
  have h1 := card_perp u v hu hv
  have h2 := card_par u v m0 hm0 hm00
  have hsub : V3.filter (fun m => dot m (Xv u v) = 0) ⊆
      V3.filter (fun m1 => dot m1 (Xv u v) = 0 ∧ ¬ k0 m0 m1 = 0) ∪
        V3.filter (fun m1 => dot m1 (Xv u v) = 0 ∧ k0 m0 m1 = 0) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hk : k0 m0 m = 0
    · exact Or.inr ⟨hm.1, hm.2, hk⟩
    · exact Or.inl ⟨hm.1, hm.2, hk⟩
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

def Fib (uv : F × F) : Finset ((Fin 3 → F) × (Fin 3 → F)) :=
  (V3 ×ˢ V3).filter (fun p => dot p.1 (Xv uv.1 uv.2) = 0 ∧ dot p.2 (Xv uv.1 uv.2) = 0 ∧
    ¬ k0 p.1 p.2 = 0)

lemma card_Fib (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) :
    (2002 * 2001) * (2002 * 2001 - 2002) ≤ (Fib (u, v)).card := by
  have hsig : ((V3.filter (fun m => dot m (Xv u v) = 0)).sigma
      (fun m0 => V3.filter (fun m1 => dot m1 (Xv u v) = 0 ∧ ¬ k0 m0 m1 = 0))).card ≤
      (Fib (u, v)).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x.1, x.2))
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Fib, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2, hx.2.2.1, hx.2.2.2⟩
    · intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      exact Sigma.ext h.1 (heq_of_eq h.2)
  refine le_trans ?_ hsig
  rw [Finset.card_sigma]
  calc (2002 * 2001) * (2002 * 2001 - 2002)
      ≤ (V3.filter (fun m => dot m (Xv u v) = 0)).card * (2002 * 2001 - 2002) :=
        Nat.mul_le_mul_right _ (card_perp u v hu hv)
    _ = ∑ _m0 ∈ V3.filter (fun m => dot m (Xv u v) = 0), (2002 * 2001 - 2002) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro m0 hm0
        rw [Finset.mem_filter, mem_V3] at hm0
        exact card_good u v hu hv m0 hm0.2 (hm0.1 0)

lemma Fib_det {uv : F × F} {p : (Fin 3 → F) × (Fin 3 → F)} (hp : p ∈ Fib uv) :
    k1 p.1 p.2 = uv.1 * k0 p.1 p.2 ∧ k2 p.1 p.2 = uv.2 * k0 p.1 p.2 := by
  rw [Fib, Finset.mem_filter, dot_Xv, dot_Xv] at hp
  obtain ⟨_, h0, h1, _⟩ := hp
  simp only [k0, k1, k2]
  constructor
  · linear_combination (p.1 2) * h1 - (p.2 2) * h0
  · linear_combination (p.2 1) * h0 - (p.1 1) * h1

lemma Fib_k0 {uv : F × F} {p : (Fin 3 → F) × (Fin 3 → F)} (hp : p ∈ Fib uv) :
    k0 p.1 p.2 ≠ 0 := by
  rw [Fib, Finset.mem_filter] at hp
  exact hp.2.2.2

lemma Fib_mem {uv : F × F} {p : (Fin 3 → F) × (Fin 3 → F)} (hp : p ∈ Fib uv) :
    p.1 ∈ V3 ∧ p.2 ∈ V3 ∧ dot p.1 (Xv uv.1 uv.2) = 0 ∧ dot p.2 (Xv uv.1 uv.2) = 0 := by
  rw [Fib, Finset.mem_filter, Finset.mem_product] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2.1⟩

lemma Fib_disj (S : Finset (F × F)) : (S : Set (F × F)).PairwiseDisjoint Fib := by
  intro x _ y _ hxy
  show Disjoint (Fib x) (Fib y)
  rw [Finset.disjoint_left]
  intro p hpx hpy
  apply hxy
  have hk := Fib_k0 hpx
  obtain ⟨a1, a2⟩ := Fib_det hpx
  obtain ⟨b1, b2⟩ := Fib_det hpy
  exact Prod.ext (mul_right_cancel₀ hk (a1.symm.trans b1)) (mul_right_cancel₀ hk (a2.symm.trans b2))

def Line (ab : F × F) : Finset (F × F) :=
  (Bp ×ˢ Bp).filter (fun uv => uv.2 = ab.1 * uv.1 - ab.2)

lemma card_Line (ab : F × F) (hb : ab.2 ≠ 0) : 2001 ≤ (Line ab).card := by
  have h1 : (Bp.filter (fun u => ab.1 * u - ab.2 = 0)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb'
    rw [Finset.mem_filter] at ha hb'
    have ha1 : ab.1 ≠ 0 := by
      intro h
      have e := ha.2
      rw [h, zero_mul, zero_sub, neg_eq_zero] at e
      exact hb e
    exact mul_left_cancel₀ ha1 (by linear_combination ha.2 - hb'.2)
  have h2 := Finset.card_filter_add_card_filter_not (s := Bp) (fun u => ab.1 * u - ab.2 = 0)
  rw [card_Bp] at h2
  have h3 : (Bp.filter (fun u => ¬ (ab.1 * u - ab.2 = 0))).card ≤ (Line ab).card := by
    apply Finset.card_le_card_of_injOn (fun u => (u, ab.1 * u - ab.2))
    · intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      exact Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hu1, mem_Bp.2 hu2⟩, rfl⟩)
    · intro u _ u' _ h
      simp only [Prod.mk.injEq] at h
      exact h.1
  omega

lemma card_Line_inter (ab cd : F × F) (h : ab ≠ cd) : (Line ab ∩ Line cd).card ≤ 1 := by
  apply Finset.card_le_one.2
  intro x hx y hy
  simp only [Finset.mem_inter, Line, Finset.mem_filter] at hx hy
  by_cases hac : ab.1 = cd.1
  · exfalso
    apply h
    exact Prod.ext hac (by linear_combination hx.1.2 - hx.2.2 + x.1 * hac)
  · have hx1 : (ab.1 - cd.1) * x.1 = ab.2 - cd.2 := by linear_combination hx.2.2 - hx.1.2
    have hy1 : (ab.1 - cd.1) * y.1 = ab.2 - cd.2 := by linear_combination hy.2.2 - hy.1.2
    have h1 : x.1 = y.1 := mul_left_cancel₀ (sub_ne_zero.2 hac) (hx1.trans hy1.symm)
    have h2 : x.2 = y.2 := by rw [hx.1.2, hy.1.2, h1]
    exact Prod.ext h1 h2

lemma card_S_aux (Λ : Finset (F × F)) (hΛ : ∀ ab ∈ Λ, ab.2 ≠ 0) :
    Λ.card * 4003 ≤ 2 * (Λ.biUnion Line).card + Λ.card * Λ.card := by
  induction Λ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ ab ∈ s, ab.2 ≠ 0 := fun ab h => hΛ ab (Finset.mem_insert_of_mem h)
    have ih' := ih hs
    have hLa := card_Line a (hΛ a (Finset.mem_insert_self a s))
    have hinter : (Line a ∩ s.biUnion Line).card ≤ s.card := by
      rw [Finset.inter_biUnion]
      calc (s.biUnion fun b => Line a ∩ Line b).card ≤ ∑ b ∈ s, (Line a ∩ Line b).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ s, 1 := by
            apply Finset.sum_le_sum
            intro b hb
            exact card_Line_inter a b (fun h => ha (by rw [h]; exact hb))
        _ = s.card := by simp
    have hu := Finset.card_union_add_card_inter (Line a) (s.biUnion Line)
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem ha]
    clear hΛ hs ih ha
    nlinarith [ih', hLa, hinter, hu]

def pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 30 ×ˢ Finset.Icc 1 30).filter (fun st => st.1 < st.2)

lemma card_pairs : pairs.card = 435 := by decide +kernel

lemma mem_pairs {st : ℕ × ℕ} : st ∈ pairs ↔ 1 ≤ st.1 ∧ st.1 ≤ 30 ∧ 1 ≤ st.2 ∧ st.2 ≤ 30 ∧
    st.1 < st.2 := by
  rw [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  tauto

lemma natCast_ne_zero_small (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 2002) : (n : F) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma natCast_inj_small (a b : ℕ) (ha : a < 2003) (hb : b < 2003) (h : (a : F) = (b : F)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

def lam (st : ℕ × ℕ) : F × F := (((st.1 + st.2 : ℕ) : F), ((st.1 * st.2 : ℕ) : F))

lemma lam_inj : Set.InjOn lam pairs := by
  intro x hx y hy h
  rw [Finset.mem_coe, mem_pairs] at hx hy
  simp only [lam, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have bx : x.1 * x.2 ≤ 30 * 30 := Nat.mul_le_mul hx.2.1 hx.2.2.2.1
  have hby : y.1 * y.2 ≤ 30 * 30 := Nat.mul_le_mul hy.2.1 hy.2.2.2.1
  have h1' := natCast_inj_small _ _ (by omega) (by omega) h1
  have h2' := natCast_inj_small _ _ (by omega) (by omega) h2
  have h1z : (x.1 : ℤ) + x.2 = y.1 + y.2 := by exact_mod_cast h1'
  have h2z : (x.1 : ℤ) * x.2 = y.1 * y.2 := by exact_mod_cast h2'
  have e : ((x.1 : ℤ) - y.1) * ((x.1 : ℤ) - y.2) = 0 := by
    linear_combination (x.1 : ℤ) * h1z - h2z
  rcases mul_eq_zero.1 e with e | e
  · exact Prod.ext (by omega) (by omega)
  · exfalso
    omega

irreducible_def Λ0 : Finset (F × F) := pairs.image lam

lemma card_Λ0 : Λ0.card = 435 := by
  rw [Λ0_def, Finset.card_image_of_injOn lam_inj, card_pairs]

lemma lam_b_ne (st : ℕ × ℕ) (h : st ∈ pairs) : (lam st).2 ≠ 0 := by
  rw [mem_pairs] at h
  have h2 : st.1 * st.2 ≤ 30 * 30 := Nat.mul_le_mul h.2.1 h.2.2.2.1
  have h1 : 1 ≤ st.1 * st.2 := Nat.mul_pos (by omega) (by omega)
  exact natCast_ne_zero_small _ h1 (by omega)

irreducible_def S0 : Finset (F × F) := Λ0.biUnion Line

lemma card_S0 : 776040 ≤ S0.card := by
  have h := card_S_aux Λ0 (by
    intro ab hab
    rw [Λ0_def, Finset.mem_image] at hab
    obtain ⟨st, hst, rfl⟩ := hab
    exact lam_b_ne st hst)
  rw [card_Λ0] at h
  rw [S0_def]
  omega

lemma mem_S0 {uv : F × F} (h : uv ∈ S0) : uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧
    ∃ st ∈ pairs, uv.2 = ((st.1 + st.2 : ℕ) : F) * uv.1 - ((st.1 * st.2 : ℕ) : F) := by
  rw [S0_def, Finset.mem_biUnion] at h
  obtain ⟨ab, hab, huv⟩ := h
  rw [Line, Finset.mem_filter, Finset.mem_product, mem_Bp, mem_Bp] at huv
  rw [Λ0_def, Finset.mem_image] at hab
  obtain ⟨st, hst, rfl⟩ := hab
  exact ⟨huv.1.1, huv.1.2, st, hst, huv.2⟩

def Pt (t : ℕ) : Fin 3 → F := ![1, (t : F), (t : F) ^ 2]

lemma dot_Pt (m : Fin 3 → F) (t : ℕ) : dot m (Pt t) = m 0 + m 1 * t + m 2 * (t : F) ^ 2 := by
  simp [dot, Pt]

lemma card_Pperp (t : ℕ) (ht : (t : F) ≠ 0) :
    (V3.filter (fun m => dot m (Pt t) = 0)).card ≤ 2002 * 2002 := by
  rw [← card_Bp, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun m => (m 0, m 1))
  · intro m hm
    obtain ⟨hm1, _⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    rw [mem_V3] at hm1
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨mem_Bp.2 (hm1 0), mem_Bp.2 (hm1 1)⟩)
  · intro m hm m' hm' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨_, e⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    obtain ⟨_, e'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm')
    rw [dot_Pt] at e e'
    refine fin3_ext h.1 h.2 ?_
    apply mul_right_cancel₀ (pow_ne_zero 2 ht)
    linear_combination e - e' - h.1 - (t : F) * h.2

def Bad : Finset ((Fin 3 → F) × (Fin 3 → F)) :=
  ((Finset.Icc 1 30).biUnion (fun t => V3.filter (fun m => dot m (Pt t) = 0))) ×ˢ V3

lemma card_Bad : Bad.card ≤ 30 * (2002 * 2002) * 2002 ^ 3 := by
  rw [Bad, Finset.card_product, card_V3]
  apply Nat.mul_le_mul_right
  calc ((Finset.Icc 1 30).biUnion (fun t => V3.filter (fun m => dot m (Pt t) = 0))).card
      ≤ ∑ t ∈ Finset.Icc 1 30, (V3.filter (fun m => dot m (Pt t) = 0)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.Icc 1 30, 2002 * 2002 := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_Icc] at ht
        exact card_Pperp t (natCast_ne_zero_small t ht.1 (by omega))
    _ = 30 * (2002 * 2002) := by simp

def F01 : Finset ((Fin 3 → F) × (Fin 3 → F)) := (S0.biUnion Fib) \ Bad

lemma card_F01 : 776040 * ((2002 * 2001) * (2002 * 2001 - 2002)) - 30 * (2002 * 2002) * 2002 ^ 3
    ≤ F01.card := by
  have h1 : 776040 * ((2002 * 2001) * (2002 * 2001 - 2002)) ≤ (S0.biUnion Fib).card := by
    rw [Finset.card_biUnion (Fib_disj S0)]
    calc 776040 * ((2002 * 2001) * (2002 * 2001 - 2002))
        ≤ S0.card * ((2002 * 2001) * (2002 * 2001 - 2002)) :=
          Nat.mul_le_mul_right _ card_S0
      _ = ∑ _x ∈ S0, ((2002 * 2001) * (2002 * 2001 - 2002)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ S0, (Fib x).card := by
          apply Finset.sum_le_sum
          intro x hx
          obtain ⟨h1, h2, _⟩ := mem_S0 hx
          exact card_Fib x.1 x.2 h1 h2
  have h2 := Finset.le_card_sdiff Bad (S0.biUnion Fib)
  have h3 := card_Bad
  rw [F01]
  omega

def kv (a b : Fin 3 → F) : Fin 3 → F := ![k0 a b, k1 a b, k2 a b]

lemma card_kperp (κ : Fin 3 → F) (h : κ 0 ≠ 0) :
    (V3.filter (fun m => dot m κ = 0)).card ≤ 2002 * 2002 := by
  rw [← card_Bp, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun m => (m 1, m 2))
  · intro m hm
    obtain ⟨hm1, _⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    rw [mem_V3] at hm1
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨mem_Bp.2 (hm1 1), mem_Bp.2 (hm1 2)⟩)
  · intro m hm m' hm' h'
    simp only [Prod.mk.injEq] at h'
    obtain ⟨_, e⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    obtain ⟨_, e'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm')
    simp only [dot] at e e'
    refine fin3_ext ?_ h'.1 h'.2
    apply mul_right_cancel₀ h
    linear_combination e - e' - κ 1 * h'.1 - κ 2 * h'.2

def Sig : Finset (Σ _ : (Fin 3 → F) × (Fin 3 → F), (Fin 3 → F)) :=
  F01.sigma (fun p => V3.filter (fun m2 => ¬ dot m2 (kv p.1 p.2) = 0))

lemma card_Sig : (776040 * ((2002 * 2001) * (2002 * 2001 - 2002)) -
    30 * (2002 * 2002) * 2002 ^ 3) * (2002 ^ 3 - 2002 * 2002) ≤ Sig.card := by
  rw [Sig, Finset.card_sigma]
  calc _ ≤ F01.card * (2002 ^ 3 - 2002 * 2002) := Nat.mul_le_mul_right _ card_F01
    _ = ∑ _p ∈ F01, (2002 ^ 3 - 2002 * 2002) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        have hk : kv p.1 p.2 0 ≠ 0 := by
          rw [F01, Finset.mem_sdiff, Finset.mem_biUnion] at hp
          obtain ⟨⟨x, _, hx⟩, _⟩ := hp
          simpa [kv] using Fib_k0 hx
        have h1 := card_kperp (kv p.1 p.2) hk
        have h2 := Finset.card_filter_add_card_filter_not (s := V3)
          (fun m2 => dot m2 (kv p.1 p.2) = 0)
        rw [card_V3] at h2
        omega

/-- Evaluation of the quadratic form with coefficient vector `a` at `s`. -/
def ev {R : Type*} [CommRing R] (a : Fin 3 → R) (s : ℕ) : R :=
  a 0 + a 1 * (s : R) + a 2 * (s : R) ^ 2

def Mat (m0 m1 m2 : Fin 3 → F) : Fin 3 × Fin 3 → F := fun ij => ![m0, m1, m2] ij.1 ij.2

def row {R : Type*} (M : Fin 3 × Fin 3 → R) (i : Fin 3) : Fin 3 → R := fun j => M (i, j)

def Cert (M : Fin 3 × Fin 3 → F) : Prop :=
  ∃ s ∈ Finset.Icc 1 30, ∃ t ∈ Finset.Icc 1 30, s ≠ t ∧ ev (row M 0) s ≠ 0 ∧
    ev (row M 0) t ≠ 0 ∧ ev (row M 0) s * ev (row M 1) t = ev (row M 0) t * ev (row M 1) s

open Classical in
noncomputable def Sf : Finset (Fin 3 × Fin 3 → F) :=
  (Fintype.piFinset (fun _ : Fin 3 × Fin 3 => Bp)).filter
    (fun M => (Matrix.of fun i j => M (i, j)).det ≠ 0 ∧ Cert M)

open Classical in
lemma mem_Sf {M : Fin 3 × Fin 3 → F} : M ∈ Sf ↔
    M ∈ Fintype.piFinset (fun _ : Fin 3 × Fin 3 => Bp) ∧
      (Matrix.of fun i j => M (i, j)).det ≠ 0 ∧ Cert M :=
  Finset.mem_filter

lemma det_Mat (m0 m1 m2 : Fin 3 → F) :
    (Matrix.of fun i j => Mat m0 m1 m2 (i, j)).det = dot m2 (kv m0 m1) := by
  rw [Matrix.det_fin_three]
  simp [Mat, dot, kv, k0, k1, k2] <;> ring

lemma ev_eq_dot (m : Fin 3 → F) (t : ℕ) : ev m t = dot m (Pt t) := by
  rw [dot_Pt]; rfl

lemma collide (m0 m1 : Fin 3 → F) (u : F) (s t : ℕ)
    (h0 : dot m0 (Xv u (((s + t : ℕ) : F) * u - ((s * t : ℕ) : F))) = 0)
    (h1 : dot m1 (Xv u (((s + t : ℕ) : F) * u - ((s * t : ℕ) : F))) = 0) :
    ((t : F) - s) * (ev m0 s * ev m1 t - ev m0 t * ev m1 s) = 0 := by
  rw [dot_Xv] at h0 h1
  unfold ev
  push_cast at h0 h1
  linear_combination ((t : F) - s) * (((m1 0 + m1 1 * (t : F) + m1 2 * (t : F) ^ 2) -
    (m1 0 + m1 1 * (s : F) + m1 2 * (s : F) ^ 2)) * h0 + ((m0 0 + m0 1 * (s : F) + m0 2 * (s : F) ^ 2) -
    (m0 0 + m0 1 * (t : F) + m0 2 * (t : F) ^ 2)) * h1)

lemma card_Sf : Sig.card ≤ Sf.card := by
  apply Finset.card_le_card_of_injOn (fun x => Mat x.1.1 x.1.2 x.2)
  · intro x hx
    rw [Finset.mem_coe, Sig, Finset.mem_sigma, Finset.mem_filter] at hx
    obtain ⟨hp, hm2V, hm2⟩ := hx
    rw [F01, Finset.mem_sdiff, Finset.mem_biUnion] at hp
    obtain ⟨⟨uv, huv, hfib⟩, hbad⟩ := hp
    obtain ⟨hm0V, hm1V, h0, h1⟩ := Fib_mem hfib
    obtain ⟨_, _, st, hst, huv2⟩ := mem_S0 huv
    rw [mem_pairs] at hst
    have hgood : ∀ t ∈ Finset.Icc 1 30, dot x.1.1 (Pt t) ≠ 0 := by
      intro t ht h
      apply hbad
      rw [Bad, Finset.mem_product, Finset.mem_biUnion]
      exact ⟨⟨t, ht, Finset.mem_filter.2 ⟨hm0V, h⟩⟩, hm1V⟩
    apply Finset.mem_coe.2
    apply mem_Sf.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      rintro ⟨i, j⟩
      rw [mem_V3] at hm0V hm1V hm2V
      rw [mem_Bp]
      fin_cases i
      · exact hm0V j
      · exact hm1V j
      · exact hm2V j
    · rw [det_Mat]; exact hm2
    · have hs1 : st.1 ∈ Finset.Icc 1 30 := Finset.mem_Icc.2 ⟨hst.1, hst.2.1⟩
      have ht1 : st.2 ∈ Finset.Icc 1 30 := Finset.mem_Icc.2 ⟨hst.2.2.1, hst.2.2.2.1⟩
      have hr0 : row (Mat x.1.1 x.1.2 x.2) 0 = x.1.1 := by funext j; rfl
      have hr1 : row (Mat x.1.1 x.1.2 x.2) 1 = x.1.2 := by funext j; rfl
      refine ⟨st.1, hs1, st.2, ht1, by omega, ?_, ?_, ?_⟩
      · rw [hr0, ev_eq_dot]; exact hgood _ hs1
      · rw [hr0, ev_eq_dot]; exact hgood _ ht1
      · rw [hr0, hr1]
        have hc := collide x.1.1 x.1.2 uv.1 st.1 st.2 (by rw [← huv2]; exact h0)
          (by rw [← huv2]; exact h1)
        have hne : ((st.2 : F) - st.1) ≠ 0 := by
          rw [sub_ne_zero]
          intro h
          have := natCast_inj_small _ _ (by omega) (by omega) h
          omega
        have := (mul_eq_zero.1 hc).resolve_left hne
        linear_combination this
  · intro x _ y _ h
    have h' : Mat x.1.1 x.1.2 x.2 = Mat y.1.1 y.1.2 y.2 := h
    have e0 : x.1.1 = y.1.1 := by funext j; exact congrFun h' (0, j)
    have e1 : x.1.2 = y.1.2 := by funext j; exact congrFun h' (1, j)
    have e2 : x.2 = y.2 := by funext j; exact congrFun h' (2, j)
    exact Sigma.ext (Prod.ext e0 e1) (heq_of_eq e2)

lemma card_Sf_big : 300 * 2002 ^ 8 < Sf.card := by
  have h := card_Sig.trans card_Sf
  have hnum : 300 * 2002 ^ 8 < (776040 * ((2002 * 2001) * (2002 * 2001 - 2002)) -
    30 * (2002 * 2002) * 2002 ^ 3) * (2002 ^ 3 - 2002 * 2002) := by norm_num
  exact lt_of_lt_of_le hnum h

end Cnt40

namespace G40

open scoped Matrix

abbrev K : Type := AlgebraicClosure (ZMod 2003)

noncomputable def φ : ZMod 2003 →+* K := algebraMap (ZMod 2003) K

lemma φ_inj : Function.Injective φ := φ.injective

lemma natCast_K_inj (a b : ℕ) (ha : a < 2003) (hb : b < 2003) (h : (a : K) = (b : K)) :
    a = b := by
  apply Cnt40.natCast_inj_small a b ha hb
  apply φ_inj
  rw [map_natCast, map_natCast]
  exact h

noncomputable def PK (t : ℕ) : Fin 3 → K := ![1, (t : K), (t : K) ^ 2]

lemma PK0 (t : ℕ) : PK t 0 = 1 := by first | rfl | simp [PK]
lemma PK1 (t : ℕ) : PK t 1 = (t : K) := by first | rfl | simp [PK]
lemma PK2 (t : ℕ) : PK t 2 = (t : K) ^ 2 := by first | rfl | simp [PK]

lemma ext3 {R : Type*} {a b : Fin (2 + 1) → R} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h2 : a 2 = b 2) : a = b := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma smulPK0 (c : K) (t : ℕ) : (c • PK t) 0 = c := by
  rw [Pi.smul_apply, PK0, smul_eq_mul, mul_one]

lemma smulPK1 (c : K) (t : ℕ) : (c • PK t) 1 = c * t := by
  rw [Pi.smul_apply, PK1, smul_eq_mul]

lemma smulPK2 (c : K) (t : ℕ) : (c • PK t) 2 = c * (t : K) ^ 2 := by
  rw [Pi.smul_apply, PK2, smul_eq_mul]

lemma PK_ne (t : ℕ) : PK t ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  rw [PK0, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- The punctured line through `(1, t, t²)`. -/
def Lt (t : ℕ) : Set (ProjSpace 2 K) := {x | ∃ c : K, c ≠ 0 ∧ x.1 = c • PK t}

/-- Thirty punctured lines through points of the conic `x₀x₂ = x₁²`. -/
def W0 : Set (ProjSpace 2 K) := {x | ∃ t ∈ Finset.Icc 1 30, x ∈ Lt t}

noncomputable def mkL (t : ℕ) (c : K) (hc : c ≠ 0) : ProjSpace 2 K :=
  ⟨c • PK t, smul_ne_zero hc (PK_ne t)⟩

lemma mkL_mem (t : ℕ) (c : K) (hc : c ≠ 0) : mkL t c hc ∈ Lt t := ⟨c, hc, rfl⟩

lemma Lt_coord {t : ℕ} {x : ProjSpace 2 K} (hx : x ∈ Lt t) : x.1 = x.1 0 • PK t := by
  obtain ⟨c, _, hc⟩ := hx
  have h0 : x.1 0 = c := by rw [hc, smulPK0]
  rw [h0]
  exact hc

lemma vec_eq_of {v : Fin (2 + 1) → K} {t : ℕ} (h1 : v 1 = t * v 0)
    (h2 : v 2 = (t : K) ^ 2 * v 0) : v = v 0 • PK t := by
  apply ext3
  · rw [smulPK0]
  · rw [smulPK1, h1]; ring
  · rw [smulPK2, h2]; ring

lemma vec_zero_of {v : Fin (2 + 1) → K} {t : ℕ} (h0 : v 0 = 0) (h1 : v 1 = t * v 0)
    (h2 : v 2 = (t : K) ^ 2 * v 0) : v = 0 := by
  apply ext3
  · rw [h0, Pi.zero_apply]
  · rw [h1, h0, mul_zero, Pi.zero_apply]
  · rw [h2, h0, mul_zero, Pi.zero_apply]

/-! ### Topology of `ProjSpace 2 K` -/

lemma cont_toPS : Continuous (fun p : ProjSpace 2 K =>
    AffSp.toPrimeSpectrum (show AffSp (Fin (2 + 1)) K from p.1)) := by
  have h1 : Continuous (fun p : ProjSpace 2 K => (show AffSp (Fin (2 + 1)) K from p.1)) :=
    continuous_induced_dom
  have h2 : Continuous (AffSp.toPrimeSpectrum : AffSp (Fin (2 + 1)) K → _) :=
    continuous_induced_dom
  exact h2.comp h1

lemma mem_zl (x : ProjSpace 2 K) (T : Set (MvPolynomial (Fin (2 + 1)) K)) :
    AffSp.toPrimeSpectrum (show AffSp (Fin (2 + 1)) K from x.1) ∈ PrimeSpectrum.zeroLocus T ↔
      ∀ f ∈ T, MvPolynomial.eval x.1 f = 0 := by
  rw [PrimeSpectrum.mem_zeroLocus]
  constructor
  · intro hx f hf
    have h' : f ∈ RingHom.ker (MvPolynomial.eval (show Fin (2 + 1) → K from x.1)) := hx hf
    exact RingHom.mem_ker.1 h'
  · intro hx f hf
    show f ∈ RingHom.ker (MvPolynomial.eval (show Fin (2 + 1) → K from x.1))
    exact RingHom.mem_ker.2 (hx f hf)

lemma isClosed_zero (T : Set (MvPolynomial (Fin (2 + 1)) K)) :
    IsClosed {x : ProjSpace 2 K | ∀ f ∈ T, MvPolynomial.eval x.1 f = 0} := by
  have h := (PrimeSpectrum.isClosed_zeroLocus T).preimage cont_toPS
  convert h using 1
  ext x
  exact (mem_zl x T).symm

lemma exists_of_isClosed {C : Set (ProjSpace 2 K)} (hC : IsClosed C) :
    ∃ T : Set (MvPolynomial (Fin (2 + 1)) K),
      C = {x | ∀ f ∈ T, MvPolynomial.eval x.1 f = 0} := by
  obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
  obtain ⟨C'', hC'', rfl⟩ := isClosed_induced_iff.1 hC'
  obtain ⟨T, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus C'').1 hC''
  refine ⟨T, ?_⟩
  ext x
  exact mem_zl x T

instance t1K : T1Space (ProjSpace 2 K) where
  t1 y := by
    have h := isClosed_zero (Set.range fun i : Fin (2 + 1) =>
      (MvPolynomial.X i - MvPolynomial.C (y.1 i) : MvPolynomial (Fin (2 + 1)) K))
    convert h using 1
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_setOf_eq, Set.forall_mem_range, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
    constructor
    · rintro rfl i
      rfl
    · intro hx
      exact Subtype.ext (funext hx)

lemma Lt_closed (t : ℕ) : IsClosed (Lt t) := by
  have h := isClosed_zero ({MvPolynomial.X 1 - MvPolynomial.C (t : K) * MvPolynomial.X 0,
    MvPolynomial.X 2 - MvPolynomial.C ((t : K) ^ 2) * MvPolynomial.X 0} :
      Set (MvPolynomial (Fin (2 + 1)) K))
  convert h using 1
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero]
  constructor
  · intro hx
    obtain ⟨c, _, hc⟩ := hx
    rw [hc, smulPK0, smulPK1, smulPK2]
    constructor <;> ring
  · rintro ⟨h1, h2⟩
    have h0 : x.1 0 ≠ 0 := fun h0 => x.2 (vec_zero_of h0 h1 h2)
    exact ⟨x.1 0, h0, vec_eq_of h1 h2⟩

noncomputable def gpol (t : ℕ) (f : MvPolynomial (Fin (2 + 1)) K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (PK t i) * Polynomial.X) f

lemma gpol_eval (t : ℕ) (f : MvPolynomial (Fin (2 + 1)) K) (c : K) :
    (gpol t f).eval c = MvPolynomial.eval (c • PK t) f := by
  have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom c) Polynomial.C
    (fun i => Polynomial.C (PK t i) * Polynomial.X) f
  have h1 : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id K := by
    ext a; simp
  have h2 : (⇑(Polynomial.evalRingHom c) ∘ fun i : Fin (2 + 1) => Polynomial.C (PK t i) *
      Polynomial.X) = c • PK t := by
    funext i
    simp only [Function.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  rw [h1, h2] at h
  exact h

lemma finite_or_sub (t : ℕ) {C : Set (ProjSpace 2 K)} (hC : IsClosed C) :
    (C ∩ Lt t).Finite ∨ Lt t ⊆ C := by
  obtain ⟨T, rfl⟩ := exists_of_isClosed hC
  by_cases h : ∀ f ∈ T, ∀ c : K, MvPolynomial.eval (c • PK t) f = 0
  · right
    intro x hx
    obtain ⟨c, _, hc⟩ := hx
    intro f hf
    rw [hc]
    exact h f hf c
  · left
    push_neg at h
    obtain ⟨f, hf, c0, hc0⟩ := h
    have hg : gpol t f ≠ 0 := by
      intro hg
      apply hc0
      rw [← gpol_eval, hg, Polynomial.eval_zero]
    have hroots := Polynomial.finite_setOfPred_isRoot hg
    apply Set.Finite.of_finite_image (f := fun x : ProjSpace 2 K => x.1 0)
    · apply hroots.subset
      rintro _ ⟨x, ⟨hxC, hxL⟩, rfl⟩
      show Polynomial.IsRoot (gpol t f) (x.1 0)
      rw [Polynomial.IsRoot, gpol_eval, ← Lt_coord hxL]
      exact hxC f hf
    · intro x hx y hy hxy
      have hxy' : x.1 0 = y.1 0 := hxy
      apply Subtype.ext
      rw [Lt_coord hx.2, Lt_coord hy.2, hxy']

lemma Lt_infinite (t : ℕ) : (Lt t).Infinite := by
  have h0 : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
  apply Set.Infinite.of_image (fun x : ProjSpace 2 K => x.1 0)
  apply h0.mono
  intro c hc
  exact ⟨mkL t c hc, mkL_mem t c hc, smulPK0 c t⟩

lemma Lt_irred (t : ℕ) : IsIrreducible (Lt t) := by
  refine ⟨⟨mkL t 1 one_ne_zero, mkL_mem t 1 one_ne_zero⟩, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro z1 z2 h1 h2 hsub
  by_contra hne
  rw [not_or] at hne
  rcases finite_or_sub t h1 with hf1 | hs1
  · rcases finite_or_sub t h2 with hf2 | hs2
    · apply Lt_infinite t
      apply (hf1.union hf2).subset
      intro x hx
      rcases hsub hx with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hx⟩
    · exact hne.2 hs2
  · exact hne.1 hs1

lemma finite_irred_singleton {X : Type*} [TopologicalSpace X] [T1Space X] {s : Set X}
    (hs : s.Finite) (hi : IsIrreducible s) : ∃ p, s = {p} := by
  obtain ⟨p, hp⟩ := hi.nonempty
  refine ⟨p, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 hp)⟩
  intro q hq
  by_contra hne
  have h2 : IsClosed (s \ {p}) := (hs.subset Set.diff_subset).isClosed
  rcases isPreirreducible_iff_isClosed_union_isClosed.1 hi.isPreirreducible {p} (s \ {p})
    isClosed_singleton h2 (fun x hx => (em (x = p)).elim (fun h => Or.inl h)
      (fun h => Or.inr ⟨hx, h⟩)) with h | h
  · exact hne (h hq)
  · exact (h hp).2 (Set.mem_singleton p)

lemma dich (t : ℕ) (x : TopologicalSpace.IrreducibleCloseds ↥(Lt t)) :
    (x : Set ↥(Lt t)) = Set.univ ∨ ∃ p, (x : Set ↥(Lt t)) = {p} := by
  obtain ⟨C, hC, hpre⟩ := isClosed_induced_iff.1 x.isClosed
  rcases finite_or_sub t hC with hf | hs
  · right
    apply finite_irred_singleton _ x.isIrreducible
    rw [← hpre]
    apply Set.Finite.of_finite_image (f := Subtype.val)
    · apply hf.subset
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hp, p.2⟩
    · exact Subtype.val_injective.injOn
  · left
    rw [← hpre]
    ext p
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact hs p.2

lemma Lt_dim (t : ℕ) : topologicalKrullDim ↥(Lt t) = 1 := by
  unfold topologicalKrullDim
  apply le_antisymm
  · rw [Order.krullDim_le_one_iff]
    intro x
    rcases dich t x with hx | ⟨p, hp⟩
    · right
      intro y _
      apply SetLike.coe_subset_coe.1
      rw [hx]
      exact Set.subset_univ _
    · left
      intro y hy
      have hyx : (y : Set ↥(Lt t)) ⊆ x := SetLike.coe_subset_coe.2 hy
      obtain ⟨q, hq⟩ := y.isIrreducible.nonempty
      have hq' := hyx hq
      rw [hp, Set.mem_singleton_iff] at hq'
      apply SetLike.coe_subset_coe.1
      rw [hp, Set.singleton_subset_iff, ← hq']
      exact hq
  · rw [Order.one_le_krullDim_iff]
    obtain ⟨a, ha, b, hb, hab⟩ := (Lt_infinite t).nontrivial
    haveI := Subtype.irreducibleSpace (Lt_irred t)
    refine ⟨{(⟨a, ha⟩ : ↥(Lt t))},
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩, ?_⟩
    refine lt_of_le_of_ne ?_ ?_
    · apply SetLike.coe_subset_coe.1
      exact Set.subset_univ _
    · intro h
      have hmem : (⟨b, hb⟩ : ↥(Lt t)) ∈
          (({(⟨a, ha⟩ : ↥(Lt t))} : TopologicalSpace.IrreducibleCloseds ↥(Lt t)) : Set ↥(Lt t)) := by
        rw [h]; exact Set.mem_univ _
      have hba : (⟨b, hb⟩ : ↥(Lt t)) = ⟨a, ha⟩ := hmem
      exact hab (congrArg Subtype.val hba).symm

open Classical in
lemma comps_sub {Z : Set (ProjSpace 2 K)} (hZ : Z ∈ comps W0) :
    ∃ t ∈ Finset.Icc 1 30, Z = Lt t := by
  obtain ⟨hZW, hZi, hZmax⟩ := hZ
  obtain ⟨z, hz, hZz⟩ := (isIrreducible_iff_sUnion_isClosed.1 hZi) ((Finset.Icc 1 30).image Lt)
    (by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨t, _, rfl⟩ := hz
      exact Lt_closed t)
    (by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := hZW hx
      exact Set.mem_sUnion.2 ⟨Lt t, Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht), hxt⟩)
  rw [Finset.mem_image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨t, ht, (hZmax (Lt t) (fun x hx => ⟨t, ht, hx⟩) (Lt_irred t) hZz).symm⟩

lemma hWeq : IsProjEquidim W0 0 := by
  intro Z hZ
  obtain ⟨t, _, rfl⟩ := comps_sub hZ
  rw [Lt_dim]
  first | rfl | simp | norm_num

lemma heintz_Lt (t : ℕ) : heintzDeg (Subtype.val '' Lt t : Set (Fin (2 + 1) → K)) ≤ 1 := by
  unfold heintzDeg
  apply csSup_le'
  rintro N ⟨E, hfin, rfl⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hfin).1 hlt
  obtain ⟨⟨xa, hxa, rfl⟩, haE⟩ := ha
  obtain ⟨⟨xb, hxb, rfl⟩, hbE⟩ := hb
  obtain ⟨α, _, hxaα⟩ := hxa
  obtain ⟨β, _, hxbβ⟩ := hxb
  have hαβ : α ≠ β := by
    intro h; apply hab; rw [hxaα, hxbβ, h]
  have hβα : β - α ≠ 0 := sub_ne_zero.2 (Ne.symm hαβ)
  have key : ∀ c : K, c • PK t ∈ (E : Set (Fin (2 + 1) → K)) := by
    intro c
    have hm := AffineMap.lineMap_mem ((c - α) / (β - α)) haE hbE
    rw [AffineMap.lineMap_apply_module, hxaα, hxbβ, smul_smul, smul_smul, ← add_smul] at hm
    have e : (1 - (c - α) / (β - α)) * α + (c - α) / (β - α) * β = c := by
      have : (c - α) / (β - α) * (β - α) = c - α := div_mul_cancel₀ _ hβα
      linear_combination this
    rw [e] at hm
    exact hm
  have hinf : (Subtype.val '' Lt t ∩ (E : Set (Fin (2 + 1) → K))).Infinite := by
    have h0 : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
    have hinj : Set.InjOn (fun c : K => c • PK t) {0}ᶜ := by
      intro c _ d _ h
      have h' := congrFun h 0
      simp only [Pi.smul_apply, smul_eq_mul, PK0, mul_one] at h'
      exact h'
    refine (h0.image hinj).mono ?_
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨⟨mkL t c hc, mkL_mem t c hc, rfl⟩, key c⟩
  exact hinf hfin

open Classical in
lemma projDegree_le : projDegree W0 ≤ 30 := by
  have hsub : comps W0 ⊆ ↑((Finset.Icc 1 30).image Lt) := by
    intro Z hZ
    obtain ⟨t, ht, rfl⟩ := comps_sub hZ
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht)
  have hfin : (comps W0).Finite := (Finset.finite_toSet _).subset hsub
  unfold projDegree
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ∑ Z ∈ hfin.toFinset, heintzDeg (Subtype.val '' Z : Set (Fin (2 + 1) → K))
      ≤ ∑ _Z ∈ hfin.toFinset, 1 := by
        apply Finset.sum_le_sum
        intro Z hZ
        rw [Set.Finite.mem_toFinset] at hZ
        obtain ⟨t, _, rfl⟩ := comps_sub hZ
        exact heintz_Lt t
    _ = hfin.toFinset.card := by simp
    _ ≤ ((Finset.Icc 1 30).image Lt).card := by
        apply Finset.card_le_card
        intro Z hZ
        rw [Set.Finite.mem_toFinset] at hZ
        exact Finset.mem_coe.1 (hsub hZ)
    _ ≤ (Finset.Icc 1 30).card := Finset.card_image_le
    _ = 30 := by simp

/-! ### `W0` is a projective variety -/

noncomputable def lin1 (t : ℕ) : MvPolynomial (Fin (2 + 1)) K :=
  MvPolynomial.X 1 - MvPolynomial.C (t : K) * MvPolynomial.X 0

noncomputable def lin2 (t : ℕ) : MvPolynomial (Fin (2 + 1)) K :=
  MvPolynomial.X 2 - MvPolynomial.C ((t : K) ^ 2) * MvPolynomial.X 0

noncomputable def Qc : MvPolynomial (Fin (2 + 1)) K :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 1

noncomputable def P1 : MvPolynomial (Fin (2 + 1)) K := ∏ t ∈ Finset.Icc 1 30, lin1 t

noncomputable def P2 : MvPolynomial (Fin (2 + 1)) K := ∏ t ∈ Finset.Icc 1 30, lin2 t

lemma eval_lin1 (v : Fin (2 + 1) → K) (t : ℕ) :
    MvPolynomial.eval v (lin1 t) = v 1 - t * v 0 := by
  simp [lin1]

lemma eval_lin2 (v : Fin (2 + 1) → K) (t : ℕ) :
    MvPolynomial.eval v (lin2 t) = v 2 - (t : K) ^ 2 * v 0 := by
  simp [lin2]

lemma eval_Qc (v : Fin (2 + 1) → K) : MvPolynomial.eval v Qc = v 0 * v 2 - v 1 * v 1 := by
  simp [Qc]

lemma hW : IsProjVariety W0 := by
  refine ⟨{Qc, P1, P2}, ?_, ?_⟩
  · intro f hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨1 + 1, ((MvPolynomial.isHomogeneous_X K (0 : Fin (2 + 1))).mul
        (MvPolynomial.isHomogeneous_X K (2 : Fin (2 + 1)))).sub
        ((MvPolynomial.isHomogeneous_X K (1 : Fin (2 + 1))).mul
          (MvPolynomial.isHomogeneous_X K (1 : Fin (2 + 1))))⟩
    · exact ⟨_, MvPolynomial.IsHomogeneous.prod (Finset.Icc 1 30) lin1 (fun _ => 1)
        (fun t _ => (MvPolynomial.isHomogeneous_X K (1 : Fin (2 + 1))).sub
          (MvPolynomial.isHomogeneous_C_mul_X _ (0 : Fin (2 + 1))))⟩
    · exact ⟨_, MvPolynomial.IsHomogeneous.prod (Finset.Icc 1 30) lin2 (fun _ => 1)
        (fun t _ => (MvPolynomial.isHomogeneous_X K (2 : Fin (2 + 1))).sub
          (MvPolynomial.isHomogeneous_C_mul_X _ (0 : Fin (2 + 1))))⟩
  · ext x
    simp only [projZero, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, eval_Qc, P1, P2, map_prod, eval_lin1, eval_lin2,
      Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨t, ht, c, _, hc⟩
      rw [hc, smulPK0, smulPK1, smulPK2]
      exact ⟨by ring, ⟨t, ht, by ring⟩, ⟨t, ht, by ring⟩⟩
    · rintro ⟨hQ, ⟨t, ht, h1⟩, ⟨t', _, h2⟩⟩
      have h0 : x.1 0 ≠ 0 := by
        intro h0
        apply x.2
        apply ext3
        · rw [h0, Pi.zero_apply]
        · rw [Pi.zero_apply]; linear_combination h1 + (t : K) * h0
        · rw [Pi.zero_apply]; linear_combination h2 + (t' : K) ^ 2 * h0
      have h1' : x.1 1 = t * x.1 0 := by linear_combination h1
      have h2' : x.1 2 = (t : K) ^ 2 * x.1 0 := by
        apply mul_left_cancel₀ h0
        linear_combination hQ + (x.1 1 + t * x.1 0) * h1
      exact ⟨t, ht, x.1 0, h0, vec_eq_of h1' h2'⟩

/-! ### The finite set `B` -/

noncomputable def B : Finset K := Cnt40.Bp.map ⟨φ, φ_inj⟩

lemma card_B : B.card = 2002 := by rw [B, Finset.card_map, Cnt40.card_Bp]

lemma mem_B_iff {b : K} : b ∈ B ↔ ∃ a ∈ Cnt40.Bp, φ a = b := by
  rw [B, Finset.mem_map]
  rfl

lemma hB : B.Nonempty := ⟨φ 1, mem_B_iff.2 ⟨1, Cnt40.mem_Bp.2 one_ne_zero, rfl⟩⟩

lemma hB0 : (0 : K) ∉ B := by
  intro h
  obtain ⟨a, ha, h0⟩ := mem_B_iff.1 h
  exact Cnt40.mem_Bp.1 ha (φ_inj (h0.trans (map_zero φ).symm))

lemma hBc : ∀ b ∈ B, IsAlgebraic (⊥ : Subfield K) b := by
  intro b hb
  obtain ⟨a, _, rfl⟩ := mem_B_iff.1 hb
  haveI : NeZero (2003 : ℕ) := ⟨by norm_num⟩
  have e : φ a = ((a.val : ℕ) : K) := by rw [← map_natCast φ a.val, ZMod.natCast_zmod_val]
  rw [e]
  exact isAlgebraic_natCast _

/-! ### Matrices with a `y₁`-collision -/

noncomputable def MK (M : Fin 3 × Fin 3 → ZMod 2003) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => φ (M (i, j))

lemma mulVec_PK (M : Fin 3 × Fin 3 → ZMod 2003) (u : ℕ) (i : Fin 3) :
    (MK M *ᵥ PK u) i = φ (Cnt40.ev (Cnt40.row M i) u) := by
  have e : (MK M *ᵥ PK u) i = ∑ j : Fin 3, MK M i j * PK u j := rfl
  rw [e, Fin.sum_univ_three, PK0, PK1, PK2]
  simp only [MK, Matrix.of_apply, Cnt40.ev, Cnt40.row, map_add, map_mul, map_pow, map_natCast]
  ring

lemma detK_ne (M : Fin 3 × Fin 3 → ZMod 2003)
    (hdet : (Matrix.of fun i j => M (i, j)).det ≠ 0) : (MK M).det ≠ 0 := by
  have e : (MK M).det = φ (Matrix.of fun i j => M (i, j)).det := by
    rw [RingHom.map_det]
    rfl
  rw [e]
  exact (map_ne_zero φ).2 hdet

noncomputable def vpt (A : Matrix (Fin 3) (Fin 3) K) (u : ℕ) : AffSp (Fin 0 ⊕ Fin 2) K :=
  (Sum.elim (fun j : Fin 0 => j.elim0)
    (fun j : Fin 2 => ((A *ᵥ PK u) 0)⁻¹ * (A *ᵥ PK u) j.succ) : Fin 0 ⊕ Fin 2 → K)

lemma vpt_y1 (A : Matrix (Fin 3) (Fin 3) K) (u : ℕ) :
    vpt A u (Sum.inr 0) = ((A *ᵥ PK u) 0)⁻¹ * (A *ᵥ PK u) 1 := rfl

lemma homPt_vpt (A : Matrix (Fin 3) (Fin 3) K) (u : ℕ) (h : (A *ᵥ PK u) 0 ≠ 0) :
    (homPt (m := 0) (n := 2) (vpt A u) : Fin 3 → K) = ((A *ᵥ PK u) 0)⁻¹ • (A *ᵥ PK u) := by
  funext i
  fin_cases i
  · exact (inv_mul_cancel₀ h).symm
  · rfl
  · rfl

lemma vpt_mem (M : Fin 3 × Fin 3 → ZMod 2003) (u : ℕ) (hu : u ∈ Finset.Icc 1 30)
    (h : (MK M *ᵥ PK u) 0 ≠ 0) :
    vpt (MK M) u ∈ affTrace (m := 0) (n := 2) (linImage (MK M) W0) := by
  have hc : ((MK M *ᵥ PK u) 0)⁻¹ ≠ 0 := inv_ne_zero h
  have hne : (homPt (m := 0) (n := 2) (vpt (MK M) u)) ≠ 0 := by
    intro h0
    have h1 : (1 : K) = 0 := congrFun h0 0
    exact one_ne_zero h1
  refine ⟨⟨homPt (m := 0) (n := 2) (vpt (MK M) u), hne⟩,
    ⟨mkL u _ hc, ⟨u, hu, mkL_mem u _ hc⟩, ?_⟩, rfl⟩
  show (homPt (m := 0) (n := 2) (vpt (MK M) u) : Fin 3 → K) =
    MK M *ᵥ (((MK M *ᵥ PK u) 0)⁻¹ • PK u)
  rw [Matrix.mulVec_smul, homPt_vpt (MK M) u h]

lemma not_prim (M : Fin 3 × Fin 3 → ZMod 2003)
    (hdet : (Matrix.of fun i j => M (i, j)).det ≠ 0) (hcert : Cnt40.Cert M) :
    ¬ IsPrimitiveY1 (affTrace (m := 0) (n := 2) (linImage (MK M) W0)) := by
  rintro ⟨_, _, α, _, _, hinj⟩
  obtain ⟨s, hs, t, ht, hst, hs0, ht0, hcol⟩ := hcert
  have hs30 := (Finset.mem_Icc.1 hs).2
  have ht30 := (Finset.mem_Icc.1 ht).2
  have hs0' : (MK M *ᵥ PK s) 0 ≠ 0 := by
    rw [mulVec_PK]; exact (map_ne_zero φ).2 hs0
  have ht0' : (MK M *ᵥ PK t) 0 ≠ 0 := by
    rw [mulVec_PK]; exact (map_ne_zero φ).2 ht0
  have hvs : vpt (MK M) s ∈ xFiber (affTrace (m := 0) (n := 2) (linImage (MK M) W0)) α :=
    ⟨vpt_mem M s hs hs0', fun j => j.elim0⟩
  have hvt : vpt (MK M) t ∈ xFiber (affTrace (m := 0) (n := 2) (linImage (MK M) W0)) α :=
    ⟨vpt_mem M t ht ht0', fun j => j.elim0⟩
  have hy : vpt (MK M) s (Sum.inr 0) = vpt (MK M) t (Sum.inr 0) := by
    rw [vpt_y1, vpt_y1, mulVec_PK, mulVec_PK, mulVec_PK, mulVec_PK, inv_mul_eq_div,
      inv_mul_eq_div, div_eq_div_iff ((map_ne_zero φ).2 hs0) ((map_ne_zero φ).2 ht0),
      ← map_mul φ, ← map_mul φ]
    congr 1
    linear_combination -hcol
  have heq : vpt (MK M) s = vpt (MK M) t := hinj hvs hvt hy
  have hAinj : Function.Injective (MK M).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (detK_ne M hdet)))
  have h1 := homPt_vpt (MK M) s hs0'
  have h2 := homPt_vpt (MK M) t ht0'
  rw [heq, h2, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul] at h1
  have h3 := hAinj h1
  have e0 := congrFun h3 0
  have e1 := congrFun h3 1
  simp only [Pi.smul_apply, smul_eq_mul, PK0, PK1, mul_one] at e0 e1
  rw [e0] at e1
  have hts : (t : K) = s := mul_left_cancel₀ (inv_ne_zero hs0') e1
  exact hst (natCast_K_inj s t (by omega) (by omega) hts.symm)

/-! ### Counting -/

open Classical in
noncomputable def Sbad : Finset (Fin 3 × Fin 3 → K) :=
  (Fintype.piFinset fun _ : Fin 3 × Fin 3 => B).filter
    (fun M => IsUnit (Matrix.of fun i j => M (i, j)).det ∧
      ¬ IsPrimitiveY1 (affTrace (m := 0) (n := 2) (linImage (Matrix.of fun i j => M (i, j)) W0)))

open Classical in
lemma mem_Sbad {M : Fin 3 × Fin 3 → K} : M ∈ Sbad ↔
    M ∈ Fintype.piFinset (fun _ : Fin 3 × Fin 3 => B) ∧
      (IsUnit (Matrix.of fun i j => M (i, j)).det ∧
        ¬ IsPrimitiveY1 (affTrace (m := 0) (n := 2)
          (linImage (Matrix.of fun i j => M (i, j)) W0))) :=
  Finset.mem_filter

lemma card_Sbad : 300 * 2002 ^ 8 < Sbad.card := by
  refine lt_of_lt_of_le Cnt40.card_Sf_big ?_
  apply Finset.card_le_card_of_injOn (fun M : Fin 3 × Fin 3 → ZMod 2003 => fun ij => φ (M ij))
  · intro M hM
    have hM' := Cnt40.mem_Sf.1 (Finset.mem_coe.1 hM)
    have hpi := Fintype.mem_piFinset.1 hM'.1
    apply Finset.mem_coe.2
    apply mem_Sbad.2
    refine ⟨?_, ?_, ?_⟩
    · apply Fintype.mem_piFinset.2
      intro ij
      exact mem_B_iff.2 ⟨M ij, hpi ij, rfl⟩
    · exact isUnit_iff_ne_zero.2 (detK_ne M hM'.2.1)
    · exact not_prim M hM'.2.1 hM'.2.2
  · intro M _ N _ h
    funext ij
    exact φ_inj (congrFun h ij)

lemma card_piB {ι : Type*} [Fintype ι] [DecidableEq ι] (h : Fintype.card ι = 9) :
    (Fintype.piFinset fun _ : ι => B).card = 2002 ^ 9 := by
  simp [Fintype.card_piFinset, card_B, h]

lemma card_filter_le' {α : Type*} (s : Finset α) (P : α → Prop) {dP : DecidablePred P} :
    (@Finset.filter α P dP s).card ≤ s.card :=
  Finset.card_filter_le s P

lemma card_split' {α : Type*} (s Sb : Finset α) (P Q : α → Prop) {dP : DecidablePred P}
    {dQ : DecidablePred Q} (h1 : ∀ x ∈ Sb, x ∈ s ∧ P x)
    (h2 : ∀ x ∈ s, Q x → P x ∧ x ∉ Sb) :
    (@Finset.filter α Q dQ s).card + Sb.card ≤ (@Finset.filter α P dP s).card := by
  classical
  have hdisj : Disjoint (@Finset.filter α Q dQ s) Sb := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    rw [Finset.mem_filter] at hx
    exact (h2 x hx.1 hx.2).2 hxS
  rw [← Finset.card_union_of_disjoint hdisj]
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_union] at hx
  rw [Finset.mem_filter]
  rcases hx with hx | hx
  · rw [Finset.mem_filter] at hx
    exact ⟨hx.1, (h2 x hx.1 hx.2).1⟩
  · exact h1 x hx

lemma key_contra (pd I J S c n : ℕ) (hpd : pd ≤ 30) (hc : c = 2002) (hn : n = 9)
    (hI : I ≤ 2002 ^ 9) (hJS : J + S ≤ I) (hS : 300 * 2002 ^ 8 < S)
    (h : ((1 : ℝ) - 5 * ((0 + 2 : ℕ) : ℝ) * (pd : ℝ) / (c : ℝ)) * ((I : ℝ) / (c : ℝ) ^ n) ≤
      (J : ℝ) / (c : ℝ) ^ n) : False := by
  subst hc hn
  have hpos : (0 : ℝ) < ((2002 : ℕ) : ℝ) ^ 9 := by positivity
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hpos] at h
  have hpd' : (pd : ℝ) ≤ 30 := by exact_mod_cast hpd
  have hI' : (I : ℝ) ≤ 2002 ^ 9 := by exact_mod_cast hI
  have hJS' : (J : ℝ) + S ≤ I := by exact_mod_cast hJS
  have hS' : (300 : ℝ) * 2002 ^ 8 < S := by exact_mod_cast hS
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  push_cast at h
  nlinarith [mul_nonneg (sub_nonneg.2 hpd') hI0]

end G40

/-- Disproof of `ChowFormsCH.lemma_4_8`: over `K = \overline{𝔽_{2003}}`, with `r = 0`, `e = 2`,
`W` thirty punctured lines through points of a conic and `B = 𝔽_{2003}^×`, more than
`300 · 2002⁸` invertible matrices with entries in `B` give an affine trace on which `y₁` is not
a primitive element, while the claimed bound allows at most `300 · 2002⁸` failures. -/
theorem solution : ¬ (∀ {K : Type} [inst : Field K] [inst_1 : IsAlgClosed K] {r e : ℕ}
    [inst_2 : NeZero e]
    (W : Set (ProjSpace (r + e) K)) (hW : IsProjVariety W) (hWeq : IsProjEquidim W r)
    (B : Finset K) (hB : B.Nonempty) (hB0 : (0 : K) ∉ B)
    (hBc : ∀ b ∈ B, IsAlgebraic (⊥ : Subfield K) b),
    ((1 : ℝ) - 5 * ((r + e : ℕ) : ℝ) * (projDegree W : ℝ) / (B.card : ℝ)) *
        unifProb B (fun M : Fin (r + e + 1) × Fin (r + e + 1) → K =>
          IsUnit (Matrix.of fun i j => M (i, j)).det) ≤
      unifProb B (fun M : Fin (r + e + 1) × Fin (r + e + 1) → K =>
        IsUnit (Matrix.of fun i j => M (i, j)).det ∧
        IsNoetherPosition (affTrace (m := r) (n := e) (linImage (Matrix.of fun i j => M (i, j)) W)) ∧
        IsPrimitiveY1 (affTrace (m := r) (n := e) (linImage (Matrix.of fun i j => M (i, j)) W)) ∧
        projClosure (affTrace (m := r) (n := e) (linImage (Matrix.of fun i j => M (i, j)) W))
          = linImage (Matrix.of fun i j => M (i, j)) W)) := by
  intro H
  have h := @H G40.K _ _ 0 2 _ G40.W0 G40.hW G40.hWeq G40.B G40.hB G40.hB0 G40.hBc
  unfold unifProb at h
  refine G40.key_contra _ _ _ G40.Sbad.card _ _ G40.projDegree_le G40.card_B (by simp) ?_ ?_
    G40.card_Sbad h
  · exact (G40.card_filter_le' _ _).trans (le_of_eq (G40.card_piB (by simp)))
  · refine G40.card_split' _ _ _ _ ?_ ?_
    · intro x hx
      have hx' := G40.mem_Sbad.1 hx
      exact ⟨hx'.1, hx'.2.1⟩
    · intro x _ hq
      exact ⟨hq.1, fun hx => (G40.mem_Sbad.1 hx).2.2 hq.2.2.1⟩
