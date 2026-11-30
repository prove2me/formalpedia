-- Prove2me | Definitions.hex_b9.hex_ba.Def_HRC_LA1
-- name    : HRC_LA1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:48:28.921985+00:00
-- url     : https://prove2.me/theorems/b9ba73d6-bf32-5a77-9c78-1db12815e09e
-- title:
--   Hypergraph recovery library, part LA1 (linear algebra and polynomials)
-- statement:
--   Part `HRC_LA1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component LA (linear algebra and polynomials).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Computable linear algebra over a field on list data: list polynomials (evaluation, multiplication, division with remainder, gcd, modular powers), Gaussian elimination with a correctness proof, Cauchy rational reconstruction, and Vandermonde solving / minimal recurrences via Hankel systems.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.LA.Poly`: LA/Poly — computable list polynomials over a field
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Section 5 (proof of Lemma 5.2) and Appendix A.3

import Mathlib

section
open Polynomial
namespace HypRecov.LA
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {F : Type} [Field F] [DecidableEq F]
def pEval : List F → F → F
  | [], _ => 0
  | a :: l, x => a + x * pEval l x
def pAdd : List F → List F → List F
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: pAdd p q
def pNeg (p : List F) : List F := p.map (fun a => -a)
def pSub (p q : List F) : List F := pAdd p (pNeg q)
def pScale (c : F) (p : List F) : List F := p.map (fun a => c * a)
def pMul : List F → List F → List F
  | [], _ => []
  | a :: p, q => pAdd (pScale a q) (0 :: pMul p q)
def pTrim : List F → List F
  | [] => []
  | a :: l => if (pTrim l).isEmpty ∧ a = 0 then [] else a :: pTrim l
def pDeg (p : List F) : ℕ := (pTrim p).length - 1
def pDivAux (g : List F) (d : ℕ) (li : F) : List F → List F × List F
  | [] => ([], [])
  | a :: f =>
    let qr := pDivAux g d li f
    let t := a :: qr.2
    let c := t.getD d 0 * li
    (c :: qr.1, (pSub t (pScale c g)).take d)
def pDivMod (f g : List F) : List F × List F :=
  let g' := pTrim g
  if g'.isEmpty then ([], f) else pDivAux g' (g'.length - 1) (g'.getD (g'.length - 1) 0)⁻¹ f
def pDiv (f g : List F) : List F := (pDivMod f g).1
def pMod (f g : List F) : List F := (pDivMod f g).2
def pMonic (a : List F) : List F :=
  let t := pTrim a
  if t.isEmpty then [] else pScale (t.getD (t.length - 1) 0)⁻¹ t
def pGcdAux : ℕ → List F → List F → List F
  | 0, a, _ => a
  | n + 1, a, b => if (pTrim b).isEmpty then a else pGcdAux n b (pMod a b)
def pGcd (a b : List F) : List F := pMonic (pGcdAux (b.length + 1) a b)
def pDerivAux : F → List F → List F
  | _, [] => []
  | m, a :: l => (m * a) :: pDerivAux (m + 1) l
def pDeriv : List F → List F
  | [] => []
  | _ :: l => pDerivAux 1 l
def pPowBits (m : List F) : List F → List Bool → List F
  | _, [] => pMod [1] m
  | b, bit :: bs =>
    let r := pPowBits m (pMod (pMul b b) m) bs
    if bit then pMod (pMul b r) m else r
def pPowMod (f : List F) (e : ℕ) (m : List F) : List F :=
  if (pTrim m).isEmpty then [] else pPowBits m (pMod f m) e.bits
def pFromRoots (zs : List F) : List F := zs.foldr (fun z acc => pMul [-z, 1] acc) [1]
noncomputable def toPoly : List F → F[X]
  | [] => 0
  | a :: l => C a + X * toPoly l
@[simp] theorem toPoly_nil : toPoly ([] : List F) = 0 := rfl
@[simp] theorem toPoly_cons (a : F) (l : List F) : toPoly (a :: l) = C a + X * toPoly l := rfl
theorem coeff_toPoly (l : List F) (i : ℕ) : (toPoly l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp [coeff_X_mul, ih, coeff_C]
theorem toPoly_ext {p q : List F} (h : ∀ i, p.getD i 0 = q.getD i 0) : toPoly p = toPoly q := by
  ext i; rw [coeff_toPoly, coeff_toPoly, h]
theorem getD_eq_zero_of_le {l : List F} {i : ℕ} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem eq_of_toPoly_eq {p q : List F} (hl : p.length = q.length) (h : toPoly p = toPoly q) :
    p = q := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := congrArg (fun r => Polynomial.coeff r i) h
  simp only [coeff_toPoly, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some] at this
  exact this
theorem degree_toPoly_lt (l : List F) : (toPoly l).degree < l.length := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_toPoly, getD_eq_zero_of_le hm]
theorem natDegree_toPoly_le (l : List F) : (toPoly l).natDegree ≤ l.length - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_toPoly, getD_eq_zero_of_le]
  have : l.length - 1 < m := by exact_mod_cast hm
  omega
theorem pEval_eq (l : List F) (x : F) : pEval l x = (toPoly l).eval x := by
  induction l with
  | nil => simp [pEval]
  | cons a l ih => simp [pEval, ih]
theorem getD_pAdd (p q : List F) (i : ℕ) : (pAdd p q).getD i 0 = p.getD i 0 + q.getD i 0 := by
  induction p generalizing q i with
  | nil => simp [pAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [pAdd]
    | cons b q => cases i <;> simp only [pAdd, List.getD_cons_succ, List.getD_cons_zero, ih]
theorem length_pAdd (p q : List F) : (pAdd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [pAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [pAdd]
    | cons b q => simp [pAdd, ih, Nat.succ_max_succ]
@[simp] theorem toPoly_pAdd (p q : List F) : toPoly (pAdd p q) = toPoly p + toPoly q := by
  ext i; rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, getD_pAdd]
theorem getD_pScale (c : F) (p : List F) (i : ℕ) : (pScale c p).getD i 0 = c * p.getD i 0 := by
  have := List.getD_map p 0 (n := i) (fun a => c * a)
  simpa [pScale] using this
@[simp] theorem length_pScale (c : F) (p : List F) : (pScale c p).length = p.length := by
  simp [pScale]
@[simp] theorem toPoly_pScale (c : F) (p : List F) : toPoly (pScale c p) = C c * toPoly p := by
  ext i; rw [coeff_C_mul, coeff_toPoly, coeff_toPoly, getD_pScale]
theorem getD_pNeg (p : List F) (i : ℕ) : (pNeg p).getD i 0 = - p.getD i 0 := by
  have := List.getD_map p 0 (n := i) (fun a => -a)
  simpa [pNeg] using this
@[simp] theorem length_pNeg (p : List F) : (pNeg p).length = p.length := by simp [pNeg]
@[simp] theorem toPoly_pNeg (p : List F) : toPoly (pNeg p) = - toPoly p := by
  ext i; rw [coeff_neg, coeff_toPoly, coeff_toPoly, getD_pNeg]
theorem getD_pSub (p q : List F) (i : ℕ) : (pSub p q).getD i 0 = p.getD i 0 - q.getD i 0 := by
  rw [pSub, getD_pAdd, getD_pNeg, sub_eq_add_neg]
theorem length_pSub (p q : List F) : (pSub p q).length = max p.length q.length := by
  simp [pSub, length_pAdd]
@[simp] theorem toPoly_pSub (p q : List F) : toPoly (pSub p q) = toPoly p - toPoly q := by
  simp [pSub, sub_eq_add_neg]
@[simp] theorem toPoly_pMul (p q : List F) : toPoly (pMul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [pMul]
  | cons a p ih => simp [pMul, ih]; ring
theorem length_pMul_le (p q : List F) : (pMul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [pMul]
  | cons a p ih => simp only [pMul, length_pAdd, length_pScale, List.length_cons]; omega
theorem length_pMul_cons (a : F) (p q : List F) (hq : q ≠ []) :
    (pMul (a :: p) q).length = p.length + q.length := by
  have hq' : 1 ≤ q.length := List.length_pos_iff.mpr hq
  induction p generalizing a with
  | nil => simp only [pMul, length_pAdd, length_pScale, List.length_cons, List.length_nil]; omega
  | cons b p ih =>
    have := ih b
    simp only [pMul] at this ⊢
    simp only [length_pAdd, length_pScale, List.length_cons] at this ⊢
    omega
def Trimmed (t : List F) : Prop := t = [] ∨ t.getD (t.length - 1) 0 ≠ 0
theorem getD_pTrim (l : List F) (i : ℕ) : (pTrim l).getD i 0 = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [pTrim]
  | cons a l ih =>
    simp only [pTrim]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      have h1' : pTrim l = [] := List.isEmpty_iff.mp h1
      cases i with
      | zero => simp [h2]
      | succ i => rw [List.getD_cons_succ, ← ih, h1']; simp
    · cases i with
      | zero => simp
      | succ i => simp only [List.getD_cons_succ, ih]
@[simp] theorem toPoly_pTrim (l : List F) : toPoly (pTrim l) = toPoly l :=
  toPoly_ext (getD_pTrim l)
theorem length_pTrim_le (l : List F) : (pTrim l).length ≤ l.length := by
  induction l with
  | nil => simp [pTrim]
  | cons a l ih => simp only [pTrim]; split_ifs <;> simp; omega
theorem pTrim_trimmed (l : List F) : Trimmed (pTrim l) := by
  induction l with
  | nil => simp [pTrim, Trimmed]
  | cons a l ih =>
    simp only [pTrim]
    split_ifs with h
    · simp [Trimmed]
    · right
      rcases ih with h0 | h0
      · rw [h0] at h ⊢; simp at h ⊢; exact h
      · have hpos : 0 < (pTrim l).length := by
          rcases Nat.eq_zero_or_pos (pTrim l).length with h' | h'
          · simp [List.length_eq_zero_iff.mp h'] at h0
          · exact h'
        simp only [List.length_cons, Nat.add_sub_cancel]
        obtain ⟨k, hk⟩ : ∃ k, (pTrim l).length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
        rw [hk, List.getD_cons_succ]
        rw [hk] at h0; simpa using h0
theorem Trimmed.toPoly_eq_zero_iff {t : List F} (ht : Trimmed t) : toPoly t = 0 ↔ t = [] := by
  constructor
  · intro h
    rcases ht with h0 | h0
    · exact h0
    · exfalso; apply h0; rw [← coeff_toPoly, h]; simp
  · rintro rfl; rfl
theorem Trimmed.natDegree {t : List F} (ht : Trimmed t) : (toPoly t).natDegree = t.length - 1 := by
  rcases ht with h0 | h0
  · subst h0; simp
  · apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_toPoly_le t)
    rwa [coeff_toPoly]
theorem Trimmed.leadingCoeff {t : List F} (ht : Trimmed t) :
    (toPoly t).leadingCoeff = t.getD (t.length - 1) 0 := by
  rw [Polynomial.leadingCoeff, ht.natDegree, coeff_toPoly]
theorem pTrim_eq_nil_iff (l : List F) : pTrim l = [] ↔ toPoly l = 0 := by
  rw [← (pTrim_trimmed l).toPoly_eq_zero_iff, toPoly_pTrim]
theorem pDeg_eq (p : List F) : pDeg p = (toPoly p).natDegree := by
  rw [pDeg, ← (pTrim_trimmed p).natDegree, toPoly_pTrim]
theorem pTrim_length_eq (l : List F) (h : toPoly l ≠ 0) :
    (pTrim l).length = (toPoly l).natDegree + 1 := by
  have h1 := (pTrim_trimmed l).natDegree
  rw [toPoly_pTrim] at h1
  have : pTrim l ≠ [] := fun h' => h ((pTrim_eq_nil_iff l).mp h')
  have : 0 < (pTrim l).length := List.length_pos_iff.mpr this
  omega
theorem toPoly_take_of_getD (l : List F) (d : ℕ) (hl : l.length ≤ d + 1) (hd : l.getD d 0 = 0) :
    toPoly (l.take d) = toPoly l := by
  apply toPoly_ext
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs with h
  · rfl
  · rcases Nat.lt_or_ge d i with h' | h'
    · rw [List.getElem?_eq_none (by omega)]
    · have : i = d := by omega
      subst this
      rw [← List.getD_eq_getElem?_getD, hd]; rfl
theorem pDivAux_spec (g : List F) (d : ℕ) (hg : g.length = d + 1) (hlc : g.getD d 0 ≠ 0)
    (f : List F) :
    toPoly f = toPoly (pDivAux g d (g.getD d 0)⁻¹ f).1 * toPoly g +
      toPoly (pDivAux g d (g.getD d 0)⁻¹ f).2 ∧
    (pDivAux g d (g.getD d 0)⁻¹ f).2.length ≤ d ∧
    (pDivAux g d (g.getD d 0)⁻¹ f).1.length = f.length := by
  induction f with
  | nil => simp [pDivAux]
  | cons a f ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    set qr := pDivAux g d (g.getD d 0)⁻¹ f with hqr
    simp only [pDivAux, ← hqr]
    set t := a :: qr.2 with ht
    set c := t.getD d 0 * (g.getD d 0)⁻¹ with hc
    have hlen : (pSub t (pScale c g)).length ≤ d + 1 := by
      rw [length_pSub, length_pScale, hg, ht, List.length_cons]; omega
    have hcoef : (pSub t (pScale c g)).getD d 0 = 0 := by
      rw [getD_pSub, getD_pScale, hc]; field_simp; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [toPoly_take_of_getD _ d hlen hcoef, toPoly_pSub, toPoly_pScale, ht, toPoly_cons,
        toPoly_cons, toPoly_cons, h1]
      ring
    · simp
    · simp [h3]
theorem div_mod_unique {f g q r : F[X]} (hg : g ≠ 0) (h : f = q * g + r)
    (hr : r.degree < g.degree) : f / g = q ∧ f % g = r := by
  have hdm := EuclideanDomain.div_add_mod f g
  have hd : g ∣ (f % g - r) := ⟨q - f / g, by linear_combination hdm + h⟩
  have hdeg : (f % g - r).degree < g.degree :=
    (degree_sub_le _ _).trans_lt (max_lt (degree_mod_lt _ hg) hr)
  have h0 : f % g - r = 0 := eq_zero_of_dvd_of_degree_lt hd hdeg
  have hmod : f % g = r := sub_eq_zero.mp h0
  refine ⟨?_, hmod⟩
  have : g * (f / g - q) = 0 := by linear_combination hdm + h - h0
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hg
  · exact sub_eq_zero.mp h'
theorem pDivMod_spec (f g : List F) :
    toPoly (pDivMod f g).1 = toPoly f / toPoly g ∧ toPoly (pDivMod f g).2 = toPoly f % toPoly g := by
  by_cases hg : toPoly g = 0
  · have : (pTrim g).isEmpty = true := by simp [(pTrim_eq_nil_iff g).mpr hg]
    simp [pDivMod, this, hg]
  · have hne : pTrim g ≠ [] := fun h => hg ((pTrim_eq_nil_iff g).mp h)
    have hne' : (pTrim g).isEmpty = false := by simpa using hne
    simp only [pDivMod, hne', Bool.false_eq_true, if_false]
    set g' := pTrim g with hg'
    have hpos : 0 < g'.length := List.length_pos_iff.mpr hne
    have htr : Trimmed g' := pTrim_trimmed g
    have hlc : g'.getD (g'.length - 1) 0 ≠ 0 := by
      rcases htr with h | h
      · exact absurd h hne
      · exact h
    obtain ⟨h1, h2, -⟩ := pDivAux_spec g' (g'.length - 1) (by omega) hlc f
    have hgg : toPoly g' = toPoly g := toPoly_pTrim g
    rw [hgg] at h1
    have hdeg : (toPoly (pDivAux g' (g'.length - 1) (g'.getD (g'.length - 1) 0)⁻¹ f).2).degree <
        (toPoly g).degree := by
      refine (degree_toPoly_lt _).trans_le ?_
      rw [degree_eq_natDegree hg, ← hgg, htr.natDegree]
      exact_mod_cast h2
    exact ⟨(div_mod_unique hg h1 hdeg).1.symm, (div_mod_unique hg h1 hdeg).2.symm⟩
@[simp] theorem toPoly_pDiv (f g : List F) : toPoly (pDiv f g) = toPoly f / toPoly g :=
  (pDivMod_spec f g).1
@[simp] theorem toPoly_pMod (f g : List F) : toPoly (pMod f g) = toPoly f % toPoly g :=
  (pDivMod_spec f g).2
theorem length_pDiv_le (f g : List F) : (pDiv f g).length ≤ f.length := by
  by_cases hg : (pTrim g).isEmpty
  · simp [pDiv, pDivMod, hg]
  · have hne : pTrim g ≠ [] := by simpa using hg
    have htr : Trimmed (pTrim g) := pTrim_trimmed g
    have hpos : 0 < (pTrim g).length := List.length_pos_iff.mpr hne
    have hlc : (pTrim g).getD ((pTrim g).length - 1) 0 ≠ 0 := by
      rcases htr with h | h
      · exact absurd h hne
      · exact h
    obtain ⟨-, -, h3⟩ := pDivAux_spec (pTrim g) ((pTrim g).length - 1) (by omega) hlc f
    simp only [pDiv, pDivMod, hg, Bool.false_eq_true, if_false]
    omega
theorem length_pMod_lt (f g : List F) (hg : toPoly g ≠ 0) :
    (pMod f g).length < (pTrim g).length := by
  have hne : pTrim g ≠ [] := fun h => hg ((pTrim_eq_nil_iff g).mp h)
  have hg' : (pTrim g).isEmpty = false := by simpa using hne
  have htr : Trimmed (pTrim g) := pTrim_trimmed g
  have hpos : 0 < (pTrim g).length := List.length_pos_iff.mpr hne
  have hlc : (pTrim g).getD ((pTrim g).length - 1) 0 ≠ 0 := by
    rcases htr with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨-, h2, -⟩ := pDivAux_spec (pTrim g) ((pTrim g).length - 1) (by omega) hlc f
  simp only [pMod, pDivMod, hg', Bool.false_eq_true, if_false]
  omega
theorem length_pMod_le (f g : List F) : (pMod f g).length ≤ max f.length g.length := by
  by_cases hg : toPoly g = 0
  · have : (pTrim g).isEmpty = true := by simp [(pTrim_eq_nil_iff g).mpr hg]
    simp [pMod, pDivMod, this]
  · have := length_pMod_lt f g hg
    have := length_pTrim_le g
    omega
theorem toPoly_pMonic (a : List F) :
    toPoly (pMonic a) = C (toPoly a).leadingCoeff⁻¹ * toPoly a := by
  by_cases ha : toPoly a = 0
  · have : (pTrim a).isEmpty = true := by simp [(pTrim_eq_nil_iff a).mpr ha]
    simp [pMonic, this, ha]
  · have hne : pTrim a ≠ [] := fun h => ha ((pTrim_eq_nil_iff a).mp h)
    have hg' : (pTrim a).isEmpty = false := by simpa using hne
    simp only [pMonic, hg', Bool.false_eq_true, if_false, toPoly_pScale, toPoly_pTrim]
    rw [← (pTrim_trimmed a).leadingCoeff, toPoly_pTrim]
theorem pMonic_monic (a : List F) (ha : toPoly a ≠ 0) : (toPoly (pMonic a)).Monic := by
  rw [toPoly_pMonic]
  exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr ha))
theorem length_pMonic_le (a : List F) : (pMonic a).length ≤ a.length := by
  dsimp only [pMonic]
  split_ifs
  · simp
  · simpa using length_pTrim_le a
theorem pGcdAux_spec (n : ℕ) (a b : List F) (hn : (pTrim b).length < n) :
    ∀ e : F[X], e ∣ toPoly (pGcdAux n a b) ↔ e ∣ toPoly a ∧ e ∣ toPoly b := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    intro e
    simp only [pGcdAux]
    split_ifs with hb
    · have : toPoly b = 0 := by
        rw [← pTrim_eq_nil_iff]; simpa using hb
      simp [this]
    · have hb0 : toPoly b ≠ 0 := by
        intro h; apply hb; simp [(pTrim_eq_nil_iff b).mpr h]
      have hlt : (pTrim (pMod a b)).length < n := by
        have := length_pMod_lt a b hb0
        have := length_pTrim_le (pMod a b)
        omega
      rw [ih b (pMod a b) hlt e, toPoly_pMod]
      have hdm := EuclideanDomain.div_add_mod (toPoly a) (toPoly b)
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        rw [← hdm]; exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        have : toPoly a % toPoly b = toPoly a - toPoly b * (toPoly a / toPoly b) := by
          linear_combination hdm
        rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
theorem pGcd_dvd_iff (a b : List F) (e : F[X]) :
    e ∣ toPoly (pGcd a b) ↔ e ∣ toPoly a ∧ e ∣ toPoly b := by
  have hn : (pTrim b).length < b.length + 1 := by have := length_pTrim_le b; omega
  rw [← pGcdAux_spec _ a b hn e]
  unfold pGcd
  rw [toPoly_pMonic]
  by_cases h0 : toPoly (pGcdAux (b.length + 1) a b) = 0
  · simp [h0]
  · have hu : IsUnit (C (toPoly (pGcdAux (b.length + 1) a b)).leadingCoeff⁻¹) :=
      isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr h0)))
    exact hu.dvd_mul_left
theorem pGcd_dvd_left (a b : List F) : toPoly (pGcd a b) ∣ toPoly a :=
  ((pGcd_dvd_iff a b _).mp dvd_rfl).1
theorem pGcd_dvd_right (a b : List F) : toPoly (pGcd a b) ∣ toPoly b :=
  ((pGcd_dvd_iff a b _).mp dvd_rfl).2
theorem dvd_pGcd {a b : List F} {e : F[X]} (h1 : e ∣ toPoly a) (h2 : e ∣ toPoly b) :
    e ∣ toPoly (pGcd a b) := (pGcd_dvd_iff a b e).mpr ⟨h1, h2⟩
theorem pGcd_eq_zero_iff (a b : List F) : toPoly (pGcd a b) = 0 ↔ toPoly a = 0 ∧ toPoly b = 0 := by
  constructor
  · intro h
    exact ⟨zero_dvd_iff.mp (h ▸ pGcd_dvd_left a b), zero_dvd_iff.mp (h ▸ pGcd_dvd_right a b)⟩
  · rintro ⟨h1, h2⟩
    exact zero_dvd_iff.mp (dvd_pGcd (e := 0) (by simp [h1]) (by simp [h2]))
theorem pGcd_monic (a b : List F) (h : toPoly a ≠ 0 ∨ toPoly b ≠ 0) :
    (toPoly (pGcd a b)).Monic := by
  unfold pGcd
  apply pMonic_monic
  intro h0
  have hn : (pTrim b).length < b.length + 1 := by have := length_pTrim_le b; omega
  have := (pGcdAux_spec _ a b hn 0).mp (by rw [h0])
  rcases h with h | h
  · exact h (zero_dvd_iff.mp this.1)
  · exact h (zero_dvd_iff.mp this.2)
theorem toPoly_pGcd [DecidableEq F[X]] (a b : List F) :
    toPoly (pGcd a b) = normalize (EuclideanDomain.gcd (toPoly a) (toPoly b)) := by
  by_cases h : toPoly a = 0 ∧ toPoly b = 0
  · rw [(pGcd_eq_zero_iff a b).mpr h, h.1, h.2, EuclideanDomain.gcd_zero_left, normalize_zero]
  · have hm : (toPoly (pGcd a b)).Monic := pGcd_monic a b (by tauto)
    rw [← hm.normalize_eq_self]
    apply normalize_eq_normalize
    · exact EuclideanDomain.dvd_gcd (pGcd_dvd_left a b) (pGcd_dvd_right a b)
    · exact dvd_pGcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
theorem length_pGcdAux_le (n : ℕ) (a b : List F) :
    (pGcdAux n a b).length ≤ max a.length b.length := by
  induction n generalizing a b with
  | zero => simp [pGcdAux]
  | succ n ih =>
    simp only [pGcdAux]
    split_ifs
    · omega
    · have := ih b (pMod a b)
      have := length_pMod_le a b
      omega
theorem length_pGcd_le (a b : List F) : (pGcd a b).length ≤ max a.length b.length :=
  (length_pMonic_le _).trans (length_pGcdAux_le _ _ _)
theorem getD_pDerivAux (m : F) (l : List F) (i : ℕ) :
    (pDerivAux m l).getD i 0 = (m + i) * l.getD i 0 := by
  induction l generalizing m i with
  | nil => simp [pDerivAux]
  | cons a l ih =>
    cases i with
    | zero => simp [pDerivAux]
    | succ i => simp only [pDerivAux, List.getD_cons_succ, ih]; push_cast; ring
@[simp] theorem toPoly_pDeriv (l : List F) : toPoly (pDeriv l) = derivative (toPoly l) := by
  ext i
  rw [coeff_derivative, coeff_toPoly, coeff_toPoly]
  cases l with
  | nil => simp [pDeriv]
  | cons a l => simp only [pDeriv, getD_pDerivAux, List.getD_cons_succ]; push_cast; ring
theorem length_pDeriv (l : List F) : (pDeriv l).length = l.length - 1 := by
  have : ∀ (m : F) (l : List F), (pDerivAux m l).length = l.length := by
    intro m l; induction l generalizing m with
    | nil => simp [pDerivAux]
    | cons a l ih => simp [pDerivAux, ih]
  cases l with
  | nil => simp [pDeriv]
  | cons a l => simp [pDeriv, this]
theorem mod_mod' (x m : F[X]) : x % m % m = x % m := by
  by_cases hm : m = 0
  · subst hm; simp
  · exact (div_mod_unique hm (by ring : x % m = 0 * m + x % m) (degree_mod_lt _ hm)).2
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs
theorem bitsVal_bits (e : ℕ) : bitsVal e.bits = e := by
  induction e using Nat.binaryRec with
  | zero => simp [bitsVal]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h; simp [bitsVal]
    · rw [Nat.bits_append_bit n b (by intro hn; cases b <;> simp_all)]
      cases b <;> simp [bitsVal, ih, Nat.bit] <;> omega
theorem toPoly_pPowBits (m : List F) (bs : List Bool) (b : List F) :
    toPoly (pPowBits m b bs) = toPoly b ^ bitsVal bs % toPoly m := by
  induction bs generalizing b with
  | nil => simp [pPowBits, bitsVal]
  | cons bit bs ih =>
    simp only [pPowBits]
    have key : toPoly (pPowBits m (pMod (pMul b b) m) bs) = toPoly b ^ (2 * bitsVal bs) % toPoly m := by
      rw [ih, toPoly_pMod, toPoly_pMul, pow_mul]
      rw [show toPoly b ^ 2 = toPoly b * toPoly b by ring]
      have : ∀ k : ℕ, ((toPoly b * toPoly b) % toPoly m) ^ k % toPoly m =
          (toPoly b * toPoly b) ^ k % toPoly m := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ, pow_succ, mul_mod, ihk, mul_mod ((toPoly b * toPoly b) ^ k),
            mod_mod']
      exact this _
    cases bit
    · simp [bitsVal, key]
    · simp only [if_true, toPoly_pMod, toPoly_pMul, key, bitsVal]
      rw [mul_mod, mod_mod', ← mul_mod, pow_add]
      simp [mul_comm]
theorem toPoly_pPowMod (f : List F) (e : ℕ) (m : List F) (hm : toPoly m ≠ 0) :
    toPoly (pPowMod f e m) = toPoly f ^ e % toPoly m := by
  have hne : pTrim m ≠ [] := fun h => hm ((pTrim_eq_nil_iff m).mp h)
  have hg' : (pTrim m).isEmpty = false := by simpa using hne
  simp only [pPowMod, hg', Bool.false_eq_true, if_false]
  rw [toPoly_pPowBits, bitsVal_bits, toPoly_pMod]
  induction e with
  | zero => simp
  | succ k ihk =>
    rw [pow_succ, pow_succ, mul_mod, ihk, mul_mod (toPoly f ^ k), mod_mod']
theorem length_pPowBits_le (m : List F) (hm : toPoly m ≠ 0) (bs : List Bool) (b : List F) :
    (pPowBits m b bs).length < (pTrim m).length := by
  cases bs with
  | nil => exact length_pMod_lt _ _ hm
  | cons bit bs =>
    simp only [pPowBits]
    split_ifs
    · exact length_pMod_lt _ _ hm
    · exact length_pPowBits_le m hm bs _
theorem length_pPowMod_le (f : List F) (e : ℕ) (m : List F) : (pPowMod f e m).length ≤ m.length := by
  by_cases hm : toPoly m = 0
  · have : (pTrim m).isEmpty = true := by simp [(pTrim_eq_nil_iff m).mpr hm]
    simp [pPowMod, this]
  · have hne : pTrim m ≠ [] := fun h => hm ((pTrim_eq_nil_iff m).mp h)
    have hg' : (pTrim m).isEmpty = false := by simpa using hne
    simp only [pPowMod, hg', Bool.false_eq_true, if_false]
    have := length_pPowBits_le m hm e.bits (pMod f m)
    have := length_pTrim_le m
    omega
@[simp] theorem toPoly_pFromRoots (zs : List F) :
    toPoly (pFromRoots zs) = (zs.map (fun z => X - C z)).prod := by
  induction zs with
  | nil => simp [pFromRoots]
  | cons z zs ih =>
    simp only [pFromRoots, List.foldr_cons] at ih ⊢
    rw [toPoly_pMul, ih]
    have : toPoly [-z, (1 : F)] = X - C z := by simp; ring
    rw [this, List.map_cons, List.prod_cons]
theorem length_pFromRoots (zs : List F) : (pFromRoots zs).length = zs.length + 1 := by
  induction zs with
  | nil => simp [pFromRoots]
  | cons z zs ih =>
    simp only [pFromRoots, List.foldr_cons] at ih ⊢
    rw [length_pMul_cons _ _ _ (by intro h; rw [h] at ih; simp at ih), ih]
    simp; omega
theorem fromRoots_monic (zs : List F) : ((zs.map (fun z => X - C z)).prod).Monic := by
  induction zs with
  | nil => simp
  | cons z zs ih => rw [List.map_cons, List.prod_cons]; exact (monic_X_sub_C z).mul ih
theorem natDegree_fromRoots (zs : List F) :
    ((zs.map (fun z => X - C z)).prod).natDegree = zs.length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.map_cons, List.prod_cons, (monic_X_sub_C z).natDegree_mul (fromRoots_monic zs), ih,
      natDegree_X_sub_C, List.length_cons]; ring
theorem pFromRoots_eq_take_append (zs : List F) :
    pFromRoots zs = (pFromRoots zs).take zs.length ++ [1] := by
  have hl := length_pFromRoots zs
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  by_cases hi : i < zs.length
  · rw [List.getElem_append_left (by simp [hl]; omega)]; simp
  · have hi' : i = zs.length := by omega
    subst hi'
    rw [List.getElem_append_right (by simp [hl])]
    simp only [List.length_take, hl, min_eq_left (Nat.le_succ _), Nat.sub_self,
      List.getElem_cons_zero]
    have h := (fromRoots_monic zs).coeff_natDegree
    rw [natDegree_fromRoots, ← toPoly_pFromRoots, coeff_toPoly, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1] at h
    exact h
theorem eval_fromRoots_eq_zero_iff (zs : List F) (x : F) :
    ((zs.map (fun z => X - C z)).prod).eval x = 0 ↔ x ∈ zs := by
  induction zs with
  | nil => simp
  | cons z zs ih => simp [eval_list_prod, sub_eq_zero] at ih ⊢
end HypRecov.LA

end


