-- Prove2me | solution 1 for PCNonBool.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:24:23.90534+00:00
-- url     : https://prove2.me/submissions/7a8aebf7-1960-4c1e-a213-5e6b9715c911

import Mathlib
import Definitions.hex_39.hex_3a.Def_PCNonBool_redPM
import Definitions.hex_5a.hex_89.Def_PCNonBool_restrict
import Definitions.hex_f3.hex_f1.Def_PCNonBool_BipGraph
import Definitions.hex_40.hex_a0.Def_PCNonBool_Var
import Definitions.hex_02.hex_29.Def_PCNonBool_IsDerivation
import Definitions.hex_4c.hex_a8.Def_PCNonBool_pigeonSplit
import Definitions.hex_78.hex_0a.Def_PCNonBool_splitSet
import Definitions.hex_b8.hex_8f.Def_PCNonBool_splitSeq
import Definitions.hex_87.hex_cd.Def_PCNonBool_nbrOn
import Definitions.hex_18.hex_e8.Def_PCNonBool_ppHighOn
import Definitions.hex_21.hex_06.Def_PCNonBool_touchSetOn

section
namespace PCNonBool.Dev.Red

open MvPolynomial

variable {σ F : Type*} [Field F]

variable (ρ : σ → Option F)

noncomputable def sgn [DecidableEq σ] (m : σ →₀ ℕ) : F :=
  m.prod (fun v k => (ρ v).elim 1 (fun a => a ^ k))

theorem restrict_monomial [DecidableEq σ] (m : σ →₀ ℕ) :
    restrict ρ (monomial m (1:F)) =
      monomial (m.filter (fun v => ρ v = none)) (sgn ρ m) := by
  induction m using Finsupp.induction with
  | zero =>
    have : (0 : σ →₀ ℕ).filter (fun v => ρ v = none) = 0 := by ext v; simp [Finsupp.filter_apply]
    simp [sgn, this]
  | single_add i k m' hi hk ih =>
    have e1 : (monomial (Finsupp.single i k + m') (1:F)) =
        monomial (Finsupp.single i k) 1 * monomial m' 1 := by
      rw [MvPolynomial.monomial_mul]; simp
    rw [e1, map_mul, ih]
    have e2 : sgn ρ (Finsupp.single i k + m') = sgn ρ (Finsupp.single i k) * sgn ρ m' := by
      unfold sgn
      rw [Finsupp.prod_add_index']
      · intro a; cases ρ a <;> simp
      · intro a b1 b2; cases ρ a <;> simp [pow_add]
    rw [e2, Finsupp.filter_add]
    have hs : restrict ρ (monomial (Finsupp.single i k) (1:F)) =
        monomial ((Finsupp.single i k).filter (fun v => ρ v = none)) (sgn ρ (Finsupp.single i k)) := by
      unfold sgn restrict
      rw [MvPolynomial.aeval_monomial]
      rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by cases ρ i <;> simp)]
      cases h : ρ i with
      | none =>
        have : (Finsupp.single i k).filter (fun v => ρ v = none) = Finsupp.single i k := by
          ext v; by_cases hv : v = i
          · subst hv; simp [Finsupp.filter_apply, h]
          · simp [Finsupp.filter_apply, Finsupp.single_apply, Ne.symm hv]
        rw [this]; simp [h, MvPolynomial.X_pow_eq_monomial]
      | some a =>
        have : (Finsupp.single i k).filter (fun v => ρ v = none) = 0 := by
          ext v; by_cases hv : v = i
          · subst hv; simp [Finsupp.filter_apply, h]
          · simp [Finsupp.filter_apply, Finsupp.single_apply, Ne.symm hv]
        rw [this]; simp [h]
    rw [hs, MvPolynomial.monomial_mul]

end PCNonBool.Dev.Red
end

section
namespace PCNonBool.Dev.L59

open MvPolynomial

section split

variable {F : Type*} [Field F] {U V : Type*} [DecidableEq U] [DecidableEq V]
  (G : BipGraph U V) (i : U) (j j' : V)

noncomputable def ra : Var G → Option F := fun e =>
  if e.1 = (i, j) then some (-1) else if e.1 = (i, j') then some 1 else none
noncomputable def rb : Var G → Option F := fun e =>
  if e.1 = (i, j) then some 1 else if e.1 = (i, j') then some (-1) else none

noncomputable def T1 (p : MvPolynomial (Var G) F) : MvPolynomial (Var G) F :=
  (pigeonSplit G i j j' p).1
noncomputable def T2 (p : MvPolynomial (Var G) F) : MvPolynomial (Var G) F :=
  (pigeonSplit G i j j' p).2

theorem T1_eq (p : MvPolynomial (Var G) F) :
    T1 G i j j' p = (2 : F)⁻¹ • (restrict (ra G i j j') p + restrict (rb G i j j') p) := rfl
theorem T2_eq (p : MvPolynomial (Var G) F) :
    T2 G i j j' p = (2 : F)⁻¹ • (restrict (ra G i j j') p - restrict (rb G i j j') p) := rfl

noncomputable def Tr (b : Bool) (p : MvPolynomial (Var G) F) : MvPolynomial (Var G) F :=
  if b then T2 G i j j' p else T1 G i j j' p

end split

end PCNonBool.Dev.L59

namespace PCNonBool

end PCNonBool
end

section
namespace PCNonBool.Dev.L510

open MvPolynomial Dev.L59

section
variable (F : Type*) [Field F] {U V : Type*} [DecidableEq U] [DecidableEq V]
  (G : BipGraph U V) (i : U) (j j' : V)

/-- remove the two variables of pigeon `i` at holes `j`, `j'` -/
noncomputable def strip (m : Var G →₀ ℕ) : Var G →₀ ℕ :=
  m.filter (fun e => ra (F := F) G i j j' e = none)

variable {F}

theorem rb_none_iff (e : Var G) : rb (F := F) G i j j' e = none ↔ ra (F := F) G i j j' e = none := by
  simp only [ra, rb]; split_ifs <;> simp

theorem filter_rb (m : Var G →₀ ℕ) :
    m.filter (fun e => rb (F := F) G i j j' e = none) = strip F G i j j' m := by
  unfold strip; ext e; simp [Finsupp.filter_apply, rb_none_iff]

theorem prod_ite_single {σ : Type*} [DecidableEq σ] (m : σ →₀ ℕ) (v0 : σ) (c : F) :
    m.prod (fun v k => if v = v0 then c ^ k else (1 : F)) = c ^ (m v0) := by
  unfold Finsupp.prod
  rw [Finset.prod_ite_eq']
  by_cases h : v0 ∈ m.support
  · simp [h]
  · have : m v0 = 0 := by simpa using h
    simp [h, this]

theorem ra_eq (v0 v1 : Var G) (h0 : v0.1 = (i, j)) (h1 : v1.1 = (i, j')) (e : Var G) :
    ra (F := F) G i j j' e = if e = v0 then some (-1) else if e = v1 then some 1 else none := by
  have c0 : e = v0 ↔ e.1 = (i, j) := ⟨fun h => by rw [h, h0], fun h => Subtype.ext (h.trans h0.symm)⟩
  have c1 : e = v1 ↔ e.1 = (i, j') := ⟨fun h => by rw [h, h1], fun h => Subtype.ext (h.trans h1.symm)⟩
  simp only [ra, c0, c1]

theorem rb_eq (v0 v1 : Var G) (h0 : v0.1 = (i, j)) (h1 : v1.1 = (i, j')) (e : Var G) :
    rb (F := F) G i j j' e = if e = v0 then some 1 else if e = v1 then some (-1) else none := by
  have c0 : e = v0 ↔ e.1 = (i, j) := ⟨fun h => by rw [h, h0], fun h => Subtype.ext (h.trans h0.symm)⟩
  have c1 : e = v1 ↔ e.1 = (i, j') := ⟨fun h => by rw [h, h1], fun h => Subtype.ext (h.trans h1.symm)⟩
  simp only [rb, c0, c1]

theorem sgn_ra (v0 v1 : Var G) (h0 : v0.1 = (i, j)) (h1 : v1.1 = (i, j')) (hjj : j ≠ j')
    (m : Var G →₀ ℕ) : Dev.Red.sgn (ra (F := F) G i j j') m = (-1) ^ (m v0) := by
  unfold Dev.Red.sgn
  rw [← prod_ite_single m v0 (-1)]
  apply Finsupp.prod_congr
  intro v _
  rw [ra_eq G i j j' v0 v1 h0 h1 v]
  by_cases hv : v = v0
  · simp [hv]
  · by_cases hv1 : v = v1
    · subst hv1; simp [hv]
    · simp [hv, hv1]

theorem sgn_rb (v0 v1 : Var G) (h0 : v0.1 = (i, j)) (h1 : v1.1 = (i, j')) (hjj : j ≠ j')
    (m : Var G →₀ ℕ) : Dev.Red.sgn (rb (F := F) G i j j') m = (-1) ^ (m v1) := by
  unfold Dev.Red.sgn
  rw [← prod_ite_single m v1 (-1)]
  apply Finsupp.prod_congr
  intro v _
  rw [rb_eq G i j j' v0 v1 h0 h1 v]
  by_cases hv1 : v = v1
  · subst hv1
    have : v ≠ v0 := by
      intro h; apply hjj
      have := congrArg Subtype.val h
      rw [h0, h1] at this; simpa using this.symm
    simp [this]
  · by_cases hv : v = v0
    · subst hv; simp [hv1]
    · simp [hv, hv1]

theorem coeff_restrict (ρ : Var G → Option F) (hs : ∀ m : Var G →₀ ℕ, m.filter (fun e => ρ e = none) = strip F G i j j' m)
    (p : MvPolynomial (Var G) F) (m' : Var G →₀ ℕ) :
    coeff m' (restrict ρ p) =
      ∑ m ∈ p.support, if strip F G i j j' m = m' then coeff m p * Dev.Red.sgn ρ m else 0 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro m _
  have : monomial m (coeff m p) = C (coeff m p) * monomial m 1 := by
    rw [C_mul_monomial]; simp
  have hC : restrict ρ (C (coeff m p)) = C (coeff m p) := by simp [restrict]
  rw [this, map_mul, hC, Dev.Red.restrict_monomial, hs, C_mul_monomial, coeff_monomial]

end

end PCNonBool.Dev.L510
end

section
namespace PCNonBool.Dev.L510

open MvPolynomial Dev.L59

theorem negone_add_odd {F : Type*} [Field F] (a b : ℕ) (h : (a + b) % 2 = 1) :
    (-1 : F) ^ a + (-1) ^ b = 0 := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · exfalso; rw [Nat.even_iff] at ha hb; omega
  · rw [ha.neg_one_pow, hb.neg_one_pow]; ring
  · rw [ha.neg_one_pow, hb.neg_one_pow]; ring
  · exfalso; rw [Nat.odd_iff] at ha hb; omega

theorem negone_add_even {F : Type*} [Field F] (a b : ℕ) (h : (a + b) % 2 = 0) :
    (-1 : F) ^ a - (-1) ^ b = 0 := by
  rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
  · rw [ha.neg_one_pow, hb.neg_one_pow]; ring
  · exfalso; rw [Nat.even_iff] at ha; rw [Nat.odd_iff] at hb; omega
  · exfalso; rw [Nat.odd_iff] at ha; rw [Nat.even_iff] at hb; omega
  · rw [ha.neg_one_pow, hb.neg_one_pow]; ring

section
variable {F : Type*} [Field F] {U V : Type*} [DecidableEq U] [DecidableEq V]
  (G : BipGraph U V) (i : U) (j j' : V)

theorem supp_lift (hjj : j ≠ j') (v0 v1 : Var G) (h0 : v0.1 = (i, j)) (h1 : v1.1 = (i, j'))
    (b : Bool) (p : MvPolynomial (Var G) F) (m' : Var G →₀ ℕ)
    (hm' : m' ∈ (Tr G i j j' b p).support) :
    ∃ m ∈ p.support, strip F G i j j' m = m' ∧ (m v0 + m v1) % 2 = b.toNat := by
  by_contra hcon
  push_neg at hcon
  rw [mem_support_iff] at hm'
  apply hm'
  have hrb : ∀ m : Var G →₀ ℕ, m.filter (fun e => rb (F := F) G i j j' e = none) = strip F G i j j' m :=
    filter_rb G i j j'
  have hra : ∀ m : Var G →₀ ℕ, m.filter (fun e => ra (F := F) G i j j' e = none) = strip F G i j j' m :=
    fun m => rfl
  have cA := coeff_restrict G i j j' (ra (F := F) G i j j') hra p m'
  have cB := coeff_restrict G i j j' (rb (F := F) G i j j') hrb p m'
  cases b
  · have eT : Tr G i j j' false p = T1 G i j j' p := by simp [Tr]
    rw [eT]
    simp only [T1_eq, coeff_smul, coeff_add, cA, cB, smul_eq_mul]
    rw [← Finset.sum_add_distrib]
    have : ∑ x ∈ p.support, ((if strip F G i j j' x = m' then coeff x p * Dev.Red.sgn (ra G i j j') x else 0) +
        (if strip F G i j j' x = m' then coeff x p * Dev.Red.sgn (rb G i j j') x else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      by_cases hs : strip F G i j j' m = m'
      · have := hcon m hm hs
        simp only [hs, if_true]
        rw [sgn_ra G i j j' v0 v1 h0 h1 hjj, sgn_rb G i j j' v0 v1 h0 h1 hjj, ← mul_add,
          negone_add_odd _ _ (by simpa using this), mul_zero]
      · simp [hs]
    rw [this, mul_zero]
  · have eT : Tr G i j j' true p = T2 G i j j' p := by simp [Tr]
    rw [eT]
    simp only [T2_eq, coeff_smul, coeff_sub, cA, cB, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    have : ∑ x ∈ p.support, ((if strip F G i j j' x = m' then coeff x p * Dev.Red.sgn (ra G i j j') x else 0) -
        (if strip F G i j j' x = m' then coeff x p * Dev.Red.sgn (rb G i j j') x else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      by_cases hs : strip F G i j j' m = m'
      · have := hcon m hm hs
        simp only [hs, if_true]
        rw [sgn_ra G i j j' v0 v1 h0 h1 hjj, sgn_rb G i j j' v0 v1 h0 h1 hjj, ← mul_sub,
          negone_add_even _ _ (by simp at this; omega), mul_zero]
      · simp [hs]
    rw [this, mul_zero]

end

end PCNonBool.Dev.L510
end

section
namespace PCNonBool.Dev.L510

open MvPolynomial Dev.L59

section
variable {F : Type*} [Field F] {U V : Type*} [DecidableEq U] [DecidableEq V]
  (G : BipGraph U V) (i : U) (j j' : V)

theorem strip_apply (m : Var G →₀ ℕ) (e : Var G) (he : e.1.1 ≠ i) :
    strip F G i j j' m e = m e := by
  unfold strip
  rw [Finsupp.filter_apply]
  have : ra (F := F) G i j j' e = none := by
    have h1 : e.1 ≠ (i, j) := fun h => he (by rw [h])
    have h2 : e.1 ≠ (i, j') := fun h => he (by rw [h])
    simp [ra, h1, h2]
  simp [this]

theorem oddHoles_strip (Va : Finset V) (m0 m1 : Var G →₀ ℕ) (u : U) (hu : u ≠ i) :
    oddHolesOn G Va (strip F G i j j' m0 + strip F G i j j' m1) u = oddHolesOn G Va (m0 + m1) u := by
  unfold oddHolesOn edgeExp
  apply Finset.filter_congr
  intro v hv
  have hadj : G.Adj u v := (Finset.mem_filter.mp hv).2
  simp only [hadj, dif_pos]
  rw [Finsupp.add_apply, Finsupp.add_apply, strip_apply G i j j' m0 _ hu, strip_apply G i j j' m1 _ hu]

theorem ppdeg_strip_le (Ua : Finset U) (Va : Finset V) (m0 m1 : Var G →₀ ℕ) :
    ppdegOn G (Ua.erase i) Va s(strip F G i j j' m0, strip F G i j j' m1) ≤
      ppdegOn G Ua Va s(m0, m1) := by
  simp only [ppdegOn, Sym2.lift_mk]
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_filter] at hu ⊢
  obtain ⟨hu1, hu2⟩ := hu
  have hui : u ≠ i := (Finset.mem_erase.mp hu1).1
  rw [oddHoles_strip G i j j' Va m0 m1 u hui] at hu2
  exact ⟨(Finset.mem_erase.mp hu1).2, hu2⟩

end

end PCNonBool.Dev.L510

namespace PCNonBool

open Dev.L510 Dev.L59 in
theorem chk_lemma_5_10 {F : Type*} [Field F] {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] (hF : ringChar F ≠ 2)
    (G : BipGraph U V) (Ua : Finset U) (Va : Finset V) (D : ℝ) (i : U) (j j' : V)
    (hi : i ∈ Ua) (hj : j ∈ nbrOn G Va i) (hj' : j' ∈ nbrOn G Va i) (hjj : j ≠ j')
    (π : List (MvPolynomial (Var G) F)) (hπ : ∀ p ∈ π, redPM p = p) :
    (ppHighOn G (Ua.erase i) Va D (splitSeq G i j j' π)).card ≤
      (ppHighOn G Ua Va D π \ touchSetOn G Ua Va D i j j' π).card := by
  classical
  have hAj : G.Adj i j := (Finset.mem_filter.mp hj).2
  have hAj' : G.Adj i j' := (Finset.mem_filter.mp hj').2
  set v0 : Var G := ⟨(i, j), hAj⟩ with hv0
  set v1 : Var G := ⟨(i, j'), hAj'⟩ with hv1
  have key : ∀ q ∈ ppHighOn G (Ua.erase i) Va D (splitSeq G i j j' π),
      ∃ q' ∈ ppHighOn G Ua Va D π \ touchSetOn G Ua Va D i j j' π,
        Sym2.map (strip F G i j j') q' = q := by
    intro q hq
    simp only [ppHighOn, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter] at hq
    obtain ⟨r, hr, hqr, hD⟩ := hq
    simp only [splitSeq, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨p, hp, hrp⟩ := hr
    obtain ⟨b, hb⟩ : ∃ b : Bool, r = Tr G i j j' b p := by
      rcases hrp with h | h
      · exact ⟨false, by simp [Tr, T1, h]⟩
      · exact ⟨true, by simp [Tr, T2, h]⟩
    subst hb
    induction q using Sym2.ind with
    | _ a0 a1 =>
    simp only [qset, Finset.mem_sym2_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at hqr
    obtain ⟨ha0, ha1⟩ := hqr
    obtain ⟨m0, hm0, hs0, hp0⟩ := supp_lift G i j j' hjj v0 v1 rfl rfl b p a0 ha0
    obtain ⟨m1, hm1, hs1, hp1⟩ := supp_lift G i j j' hjj v0 v1 rfl rfl b p a1 ha1
    have hmem : s(m0, m1) ∈ ppHighOn G Ua Va D π := by
      simp only [ppHighOn, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter]
      refine ⟨p, hp, ?_, ?_⟩
      · simp only [qset, Finset.mem_sym2_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
        exact ⟨hm0, hm1⟩
      · refine le_trans hD ?_
        rw [← hs0, ← hs1]
        exact_mod_cast ppdeg_strip_le G i j j' Ua Va m0 m1
    refine ⟨s(m0, m1), ?_, ?_⟩
    · rw [Finset.mem_sdiff]
      refine ⟨hmem, ?_⟩
      intro hT
      simp only [touchSetOn, Finset.mem_filter] at hT
      have ht := hT.2
      simp only [touches, Sym2.lift_mk, edgeExp, hAj, hAj', dif_pos, Finsupp.add_apply] at ht
      change Xor (Odd (m0 ⟨(i, j), hAj⟩ + m1 ⟨(i, j), hAj⟩)) (Odd (m0 ⟨(i, j'), hAj'⟩ + m1 ⟨(i, j'), hAj'⟩)) at ht
      have e0 : (m0 v0 + m0 v1) % 2 = b.toNat := hp0
      have e1 : (m1 v0 + m1 v1) % 2 = b.toNat := hp1
      rcases ht with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
      · rw [Nat.odd_iff] at ha; apply hb'; rw [Nat.odd_iff]
        simp only [hv0, hv1] at e0 e1; omega
      · rw [Nat.odd_iff] at ha; apply hb'; rw [Nat.odd_iff]
        simp only [hv0, hv1] at e0 e1; omega
    · rw [Sym2.map_pair_eq, hs0, hs1]
  refine Finset.card_le_card_of_injOn
    (fun q => if h : ∃ q' ∈ ppHighOn G Ua Va D π \ touchSetOn G Ua Va D i j j' π,
        Sym2.map (strip F G i j j') q' = q then h.choose else q) ?_ ?_
  · intro q hq
    have h := key q hq
    simp only [Finset.mem_coe] at hq ⊢
    simp only [h, dif_pos]
    exact (Classical.choose_spec h).1
  · intro q1 hq1 q2 hq2 heq
    have h1 := key q1 hq1
    have h2 := key q2 hq2
    simp only [h1, h2, dif_pos] at heq
    calc q1 = Sym2.map (strip F G i j j') (Classical.choose h1) := (Classical.choose_spec h1).2.symm
      _ = Sym2.map (strip F G i j j') (Classical.choose h2) := by
        have : Classical.choose h1 = Classical.choose h2 := heq
        rw [this]
      _ = q2 := (Classical.choose_spec h2).2

end PCNonBool
end

theorem solution : type_of% @PCNonBool.chk_lemma_5_10 := @PCNonBool.chk_lemma_5_10
