-- Prove2me | solution 1 for inverse_hilbert_lcm_diagonal_and_gcd
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T01:57:40.799333+00:00
-- url     : https://prove2.me/submissions/14035fff-a4c2-45f2-9aa1-250e41c3f0dc

import Mathlib
import Theorems.hex_9f.hex_82.Thm_inverse_hilbert_lcm_square_iff_composite

namespace HilbertDiagonalAux
private abbrev v (p a : ℕ) := a.factorization p
private abbrev f (p a : ℕ) := v p a.factorial
private def weight (r i : ℕ) := (r+1) * (r.choose i) * ((r+1+i).choose i)
private def entry (r i j : ℕ) := (i+j+1) * (r+1+i).choose (r-j) *
  (r+1+j).choose (r-i) * ((i+j).choose i)^2
private def rows (r : ℕ) := Finset.range (r+1)
private def L (r : ℕ) := (rows r).lcm (weight r)
private def M (r : ℕ) := (rows r ×ˢ rows r).lcm (fun z => entry r z.1 z.2)
private theorem row {r i : ℕ} : i ∈ rows r ↔ i ≤ r := by simp [rows]
private theorem vmul (p : ℕ) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    v p (a*b) = v p a + v p b := by simp [v, Nat.factorization_mul ha.ne' hb.ne']
private theorem vsq (p a : ℕ) : v p (a^2) = 2*v p a := by
  simp [v, Nat.factorization_pow]
private theorem vc (p : ℕ) {a k : ℕ} (h : k≤a) :
    v p (a.choose k) + f p k + f p (a-k) = f p a := by
  have h' := congrArg (v p) (Nat.choose_mul_factorial_mul_factorial h)
  simpa only [vmul p (Nat.mul_pos (Nat.choose_pos h) (Nat.factorial_pos _)) (Nat.factorial_pos _),
    vmul p (Nat.choose_pos h) (Nat.factorial_pos _)] using h'
private theorem fs (p a : ℕ) : f p (a+1) = v p (a+1) + f p a := by
  change v p ((a+1).factorial) = _
  rw [Nat.factorial_succ, vmul p (by omega) (Nat.factorial_pos _)]
private theorem wp {r i : ℕ} (h : i≤r) : 0<weight r i :=
  Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos h)) (Nat.choose_pos (by omega))
private theorem ep {r i j : ℕ} (hi : i≤r) (hj : j≤r) : 0<entry r i j :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega)))
    (pow_pos (Nat.choose_pos (by omega)) _)
private theorem vw (p : ℕ) {r i : ℕ} (hi : i≤r) :
    v p (weight r i) + f p (r-i) + 2*f p i = f p (r+1+i) := by
  have a := vc p hi
  have b := vc p (show i ≤ r+1+i by omega)
  rw [show r+1+i-i = r+1 by omega] at b
  rw [weight, vmul p (Nat.mul_pos (by omega) (Nat.choose_pos hi)) (Nat.choose_pos (by omega)),
    vmul p (by omega) (Nat.choose_pos hi)]
  have := fs p r
  omega
private theorem ve (p : ℕ) {r i j : ℕ} (hi : i≤r) (hj : j≤r) :
    v p (entry r i j) + v p (i+j+1) = v p (weight r i) + v p (weight r j) := by
  have a := vc p (show r-j ≤ r+1+i by omega)
  have b := vc p (show r-i ≤ r+1+j by omega)
  have c := vc p (show i ≤ i+j by omega)
  rw [show r+1+i-(r-j) = i+j+1 by omega] at a
  rw [show r+1+j-(r-i) = i+j+1 by omega] at b
  rw [show i+j-i = j by omega] at c
  have d := fs p (i+j)
  have u := vw p hi
  have w := vw p hj
  have h1 := Nat.choose_pos (show r-j ≤ r+1+i by omega)
  have h2 := Nat.choose_pos (show r-i ≤ r+1+j by omega)
  have h3 := Nat.choose_pos (show i ≤ i+j by omega)
  rw [entry, vmul p (Nat.mul_pos (Nat.mul_pos (by omega) h1) h2) (pow_pos h3 _),
    vmul p (Nat.mul_pos (by omega) h1) h2, vmul p (by omega) h1, vsq]
  omega
private theorem neighbor (p : ℕ) {r i : ℕ} (hi : i<r) (hn : ¬p ∣ i+1) :
    v p (weight r i) ≤ v p (weight r (i+1)) := by
  have a := vw p hi.le
  have b := vw p (show i+1≤r by omega)
  have c := fs p (r-(i+1))
  rw [show r-(i+1)+1=r-i by omega] at c
  have d := fs p (r+1+i)
  rw [show r+1+(i+1)=r+1+i+1 by omega] at b
  have z : v p (i+1) = 0 := Nat.factorization_eq_zero_of_not_dvd hn
  have := fs p i
  omega
private theorem cornerRatio (p : ℕ) {r h : ℕ} (hh : h≤r) :
    v p (weight r (r-h)) + v p ((2*r+1).choose h) =
      v p (weight r r) + 2*v p (r.choose h) := by
  have a' := vw p (show r-h≤r by omega)
  have b := vw p (show r≤r by omega)
  have c := vc p hh
  have d := vc p (show h≤2*r+1 by omega)
  rw [show r-(r-h)=h by omega, show r+1+(r-h)=2*r+1-h by omega] at a'
  rw [Nat.sub_self, show r+1+r=2*r+1 by omega] at b
  have z : f p 0 = 0 := by simp [f,v]
  omega
-- For h up to the p-primary part of N, only the first v_p(N)
-- levels in Kummer's carry count can contribute.
private theorem shortChoose {p N h : ℕ} (hp : p.Prime) (hN : 0<N)
    (hh : h ≤ p^(v p N)) : v p (N.choose h) ≤ v p N := by
  let e := v p N
  have base : p^e ∣ N := (hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl
  have hk : h≤N := hh.trans (Nat.le_of_dvd hN base)
  change (N.choose h).factorization p ≤ e
  rw [Nat.factorization_choose hp hk (Nat.lt_succ_self (Nat.log p N))]
  have sub : (Finset.Ico 1 (Nat.log p N+1)).filter
      (fun a => p^a ≤ h % p^a + (N-h) % p^a) ⊆ Finset.Icc 1 e := by
    intro a ha
    obtain ⟨ha,hcarry⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp ha).1, ?_⟩
    by_contra! hlarge
    have hpa : 0 < p^a := pow_pos hp.pos _
    have hnz : N % p^a ≠ 0 := by
      intro hz
      exact (by omega : ¬ a ≤ e) ((hp.pow_dvd_iff_le_factorization hN.ne').mp (Nat.dvd_of_mod_eq_zero hz))
    have hd : p^e ∣ N % p^a := by
      rw [Nat.mod_eq_sub_mul_div]
      exact Nat.dvd_sub base (dvd_mul_of_dvd_left (pow_dvd_pow p hlarge.le) _)
    have hle : h ≤ N % p^a := hh.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hd)
    have hb := Nat.mod_lt N hpa
    rw [Nat.mod_eq_of_lt (hle.trans_lt hb), ← Nat.mod_sub_of_le hle] at hcarry
    omega
  simpa using Finset.card_le_card sub

private theorem escapeCorner {r p : ℕ} (hp : p.Prime) (hd : p ∣ 2*r+1)
    (hlt : p<2*r+1) : ∃ j≤r, ¬p ∣ j+j+1 ∧ v p (weight r r) ≤ v p (weight r j) := by
  let N := 2*r+1
  let e := v p N
  let s := max 1 (e-1)
  have hN : 0<N := by dsimp [N]; omega
  have he : 0<e := hp.factorization_pos_of_dvd hN.ne' hd
  have hs : 0<s := by dsimp [s]; omega
  have hse : s≤e := by dsimp [s]; omega
  have h2s : e≤2*s := by dsimp [s]; omega
  have pe : p^e ∣ N := (hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl
  have ps : p^s ∣ N := (pow_dvd_pow p hse).trans pe
  have hp2 : p≠2 := by rintro rfl; omega
  have unit2 : ¬ p ∣ 2 := fun h => hp2 (by have := Nat.le_of_dvd (by decide : 0<2) h; have := hp.two_le; omega)
  have hps : p^s<N := by
    by_cases h1 : e=1
    · have : s=1 := by dsimp [s]; omega
      simpa only [this,pow_one] using hlt
    · exact (pow_lt_pow_right₀ hp.one_lt (show s<e by dsimp [s];omega)).trans_le (Nat.le_of_dvd hN pe)
  obtain ⟨t,ht⟩ := (hp.odd_of_ne_two hp2).pow (n := s)
  let h := t+1
  have hsval : 2*h=p^s+1 := by dsimp [h]; omega
  have hh : h≤r := by dsimp [N] at hps; omega
  have hk : h≤p^e := by have := Nat.pow_le_pow_right hp.pos hse; omega
  have pd : p ∣ p^s := dvd_pow_self p hs.ne'
  have unitH : ¬p ∣ h := by
    intro bad
    have b : p ∣ p^s+1 := hsval ▸ (dvd_mul_of_dvd_right bad 2)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right pd).mpr b)
  have fd : p^s ∣ 2*(r-t) := by
    have eqn : N-p^s = 2*(r-t) := by dsimp [N,h] at *; omega
    exact eqn ▸ Nat.dvd_sub ps (dvd_refl _)
  have fv := (hp.pow_dvd_iff_le_factorization (show 2*(r-t) ≠ 0 by dsimp [h] at hh; omega)).mp fd
  rw [show (2*(r-t)).factorization p = v p 2 + v p (r-t) from
    vmul p (by decide) (by dsimp [h] at hh; omega),
    show v p 2 = 0 from Nat.factorization_eq_zero_of_not_dvd unit2] at fv
  have cv := congrArg (v p) (Nat.choose_succ_right_eq r t)
  rw [vmul p (Nat.choose_pos hh) (by omega), vmul p (Nat.choose_pos (by dsimp [h] at hh; omega))
    (by dsimp [h] at hh; omega), show v p (t+1)=0 from Nat.factorization_eq_zero_of_not_dvd unitH] at cv
  have upper := shortChoose hp hN hk
  have ratio := cornerRatio p hh
  have gain : v p (weight r r) ≤ v p (weight r (r-h)) := by
    change v p ((2*r+1).choose h) ≤ e at upper
    change v p (r.choose h) + 0 = _ at cv
    omega
  refine ⟨r-h, by omega, ?_, gain⟩
  intro bad
  have d := Nat.dvd_sub hd bad
  rw [show 2*r+1-(r-h+(r-h)+1)=2*h by omega] at d
  exact (hp.dvd_mul.mp d).elim unit2 unitH
private theorem lcBound {ι : Type*} (s : Finset ι) (w : ι → ℕ) (p b : ℕ)
    (hw : ∀ i∈s, 0<w i) (hb : ∀ i∈s, v p (w i)≤b) :
    v p (s.lcm w) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v]
  | @insert i s hi ih =>
    have hpos : s.lcm w ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun j hj =>
      (hw j (Finset.mem_insert_of_mem hj)).ne'
    have h1 := hb i (Finset.mem_insert_self ..)
    have h2 := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    rw [Finset.lcm_insert]
    change ((w i).lcm (s.lcm w)).factorization p ≤ b
    rw [Nat.factorization_lcm (hw i (Finset.mem_insert_self ..)).ne' hpos]
    exact max_le h1 h2
private theorem lcMember {ι : Type*} {s : Finset ι} {w : ι → ℕ} (p : ℕ)
    (hw : ∀ i∈s, 0<w i) {i : ι} (hi : i∈s) : v p (w i) ≤ v p (s.lcm w) :=
  Nat.factorization_le_factorization_of_dvd_right (Finset.dvd_lcm hi) (hw i hi).ne'
    (Finset.lcm_ne_zero_iff.mpr (fun j hj => (hw j hj).ne'))
private theorem lw {r i : ℕ} (p : ℕ) (h : i≤r) : v p (weight r i) ≤ v p (L r) :=
  lcMember p (fun _ hj => wp (row.mp hj)) (row.mpr h)
private theorem entriesPos {r : ℕ} (z : ℕ × ℕ) (hz : z∈rows r ×ˢ rows r) : 0<entry r z.1 z.2 :=
  ep (row.mp (Finset.mem_product.mp hz).1) (row.mp (Finset.mem_product.mp hz).2)
private theorem diagLower {r j : ℕ} (p : ℕ) (h : j≤r) : v p (entry r j j) ≤ v p (M r) :=
  lcMember p (entriesPos (r:=r)) (i:=(j,j)) (Finset.mem_product.mpr ⟨row.mpr h,row.mpr h⟩)
private theorem normalVal {r p : ℕ} (hp : p.Prime) (hne : p≠2*r+1) :
    v p (M r) = 2*v p (L r) := by
  apply Nat.le_antisymm
  · apply lcBound _ _ _ _ (entriesPos (r:=r))
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have iok : i≤r := row.mp hi
    have jok : j≤r := row.mp hj
    have := ve p iok jok
    have := lw p iok
    have := lw p jok
    change v p (entry r i j) ≤ _
    omega
  · obtain ⟨i,hi,hm⟩ := (rows r).exists_max_image (fun i => v p (weight r i)) ⟨r,row.mpr le_rfl⟩
    have hi' := row.mp hi
    have ht : v p (L r) ≤ v p (weight r i) :=
      lcBound _ _ _ _ (fun _ hj => wp (row.mp hj)) hm
    suffices hgood : ∃ j≤r, ¬p ∣ j+j+1 ∧ v p (weight r i) ≤ v p (weight r j) by
      obtain ⟨j,hj,hu,hg⟩ := hgood
      have hv := ve p hj hj
      have hz : v p (j+j+1)=0 := Nat.factorization_eq_zero_of_not_dvd hu
      have := diagLower p hj
      omega
    by_cases hd : p ∣ i+i+1
    · by_cases last : i=r
      · subst i
        rw [show r+r+1=2*r+1 by omega] at hd
        exact escapeCorner hp hd (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne)
      · have hu : ¬p ∣ i+1 := by
          intro b
          have d := Nat.dvd_sub (dvd_mul_of_dvd_right b 2) hd
          rw [show 2*(i+1)-(i+i+1)=1 by omega] at d
          exact hp.not_dvd_one d
        refine ⟨i+1, by omega, ?_, neighbor p (by omega) hu⟩
        intro b
        have d := Nat.dvd_sub b hd
        rw [show i+1+(i+1)+1-(i+i+1)=2 by omega] at d
        have := Nat.le_of_dvd (by decide : 0<2) d
        have := hp.two_le
        have : p=2 := by omega
        subst p
        omega
    · exact ⟨i,hi',hd,le_rfl⟩
private theorem extreme {r p : ℕ} (hp : p.Prime) (eqn : p=2*r+1) :
    v p (L r)=1 ∧ v p (M r)=1 := by
  have ltFact {k : ℕ} (hk : k<p) : f p k=0 := Nat.factorization_factorial_eq_zero_of_lt hk
  have hcorner : v p (weight r r)=1 := by
    have a := vw p (show r≤r by omega)
    have b := fs p (2*r)
    rw [← eqn] at b
    have z : v p p=1 := hp.factorization_self
    rw [Nat.sub_self, show r+1+r=p by omega] at a
    have := ltFact (k:=2*r) (by omega)
    have := ltFact (k:=r) (by omega)
    have := ltFact (k:=0) (by omega)
    omega
  have hsmall {i : ℕ} (hi : i<r) : v p (weight r i)=0 := by
    have a := vw p hi.le
    have := ltFact (k:=r+1+i) (by omega)
    omega
  have allw {i : ℕ} (hi : i≤r) : v p (weight r i) ≤ 1 := by
    rcases lt_or_eq_of_le hi with h|rfl
    · rw [hsmall h]; omega
    · omega
  have diag : v p (entry r r r)=1 := by
    have a := ve p (show r≤r by omega) (show r≤r by omega)
    rw [show r+r+1=p by omega, show v p p=1 from hp.factorization_self] at a
    omega
  constructor
  · apply Nat.le_antisymm
    · exact lcBound (rows r) (weight r) p 1 (fun _ hi => wp (row.mp hi)) (fun _ hi => allw (row.mp hi))
    · rw [← hcorner]; exact lw p (show r≤r by omega)
  · apply Nat.le_antisymm _ (by simpa [diag] using diagLower p (show r≤r by omega))
    apply lcBound _ _ _ _ (entriesPos (r:=r))
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have iok : i≤r := row.mp hi
    have jok : j≤r := row.mp hj
    change v p (entry r i j) ≤ 1
    have a := ve p iok jok
    have := allw iok
    have := allw jok
    by_cases ih : i<r
    · have := hsmall ih; omega
    by_cases jh : j<r
    · have := hsmall jh; omega
    obtain rfl : i=r := by omega
    obtain rfl : j=i := by omega
    omega
private def D (r : ℕ) := (rows r).lcm (fun i => entry r i i)
private theorem Dpos (r : ℕ) : 0<D r := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
  fun _ hi => (ep (row.mp hi) (row.mp hi)).ne')
private theorem lowerD {r j : ℕ} (p : ℕ) (h : j≤r) : v p (entry r j j) ≤ v p (D r) :=
  lcMember p (fun _ hi => ep (row.mp hi) (row.mp hi)) (row.mpr h)
private theorem regularLower {r p : ℕ} (hp : p.Prime) (hne : p≠2*r+1) : 2*v p (L r) ≤ v p (D r) := by
  obtain ⟨i,hi,hm⟩ := (rows r).exists_max_image (fun i => v p (weight r i)) ⟨r,row.mpr le_rfl⟩
  have hi' := row.mp hi
  have ht : v p (L r) ≤ v p (weight r i) :=
    lcBound _ _ _ _ (fun _ hj => wp (row.mp hj)) hm
  suffices hgood : ∃ j≤r, ¬p ∣ j+j+1 ∧ v p (weight r i) ≤ v p (weight r j) by
    obtain ⟨j,hj,hu,hg⟩ := hgood
    have hv := ve p hj hj
    have hz : v p (j+j+1)=0 := Nat.factorization_eq_zero_of_not_dvd hu
    have := lowerD p hj
    omega
  by_cases hd : p ∣ i+i+1
  · by_cases last : i=r
    · subst i
      rw [show r+r+1=2*r+1 by omega] at hd
      exact escapeCorner hp hd (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne)
    · have hu : ¬p ∣ i+1 := by
        intro b
        have d := Nat.dvd_sub (dvd_mul_of_dvd_right b 2) hd
        rw [show 2*(i+1)-(i+i+1)=1 by omega] at d
        exact hp.not_dvd_one d
      refine ⟨i+1, by omega, ?_, neighbor p (by omega) hu⟩
      intro b
      have d := Nat.dvd_sub b hd
      rw [show i+1+(i+1)+1-(i+i+1)=2 by omega] at d
      have := Nat.le_of_dvd (by decide : 0<2) d
      have := hp.two_le
      have : p=2 := by omega
      subst p
      omega
  · exact ⟨i,hi',hd,le_rfl⟩
private theorem cornerDiag {r p : ℕ} (hp : p.Prime) (eqn : p=2*r+1) :
    v p (entry r r r)=1 := by
  have ltFact {k : ℕ} (hk : k<p) : f p k=0 := Nat.factorization_factorial_eq_zero_of_lt hk
  have hcorner : v p (weight r r)=1 := by
    have a := vw p (show r≤r by omega)
    have b := fs p (2*r)
    rw [← eqn] at b
    have z : v p p=1 := hp.factorization_self
    rw [Nat.sub_self, show r+1+r=p by omega] at a
    have := ltFact (k:=2*r) (by omega)
    have := ltFact (k:=r) (by omega)
    have := ltFact (k:=0) (by omega)
    omega
  have hsmall {i : ℕ} (hi : i<r) : v p (weight r i)=0 := by
    have a := vw p hi.le
    have := ltFact (k:=r+1+i) (by omega)
    omega
  have allw {i : ℕ} (hi : i≤r) : v p (weight r i) ≤ 1 := by
    rcases lt_or_eq_of_le hi with h|rfl
    · rw [hsmall h]; omega
    · omega
  have diag : v p (entry r r r)=1 := by
    have a := ve p (show r≤r by omega) (show r≤r by omega)
    rw [show r+r+1=p by omega, show v p p=1 from hp.factorization_self] at a
    omega
  exact diag
private theorem diagonalEq (r : ℕ) : D r = M r := by
  have hm : 0<M r := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
    (fun _ hi => (entriesPos _ hi).ne'))
  have hd : D r ∣ M r := Finset.lcm_dvd fun i hi => Finset.dvd_lcm
    (b:=(i,i)) (Finset.mem_product.mpr ⟨hi,hi⟩)
  apply Nat.eq_of_factorization_eq (Dpos r).ne' hm.ne'
  intro p
  apply Nat.le_antisymm (Nat.factorization_le_factorization_of_dvd_right hd (Dpos r).ne' hm.ne')
  by_cases pp : p.Prime
  · by_cases eqn : p=2*r+1
    · have a := cornerDiag pp eqn
      have b := lowerD p (r:=r) (j:=r) le_rfl
      have c := (extreme pp eqn).2
      change v p (M r) ≤ v p (D r)
      omega
    · exact (normalVal pp eqn).le.trans (regularLower pp eqn)
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
private theorem complementary {r K : ℕ} (hK : M r*K=L r^2) :
    (rows r).gcd (fun i => (2*i+1)*(L r/weight r i)^2) = K := by
  let c (i : ℕ) := (2*i+1)*(L r/weight r i)^2
  have hm : 0<M r := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
    (fun _ hi => (entriesPos _ hi).ne'))
  have prod_eq (i : ℕ) (hi : i∈rows r) : entry r i i * c i = L r^2 := by
    have h := row.mp hi
    have ha := wp h
    have he := ep h h
    have hx : entry r i i * (2*i+1) = weight r i ^2 := by
      apply Nat.eq_of_factorization_eq (Nat.mul_pos he (by omega)).ne' (pow_pos ha _).ne'
      intro p
      change v p (_ * _) = v p (_^2)
      rw [vmul p he (by omega), vsq, show 2*i+1=i+i+1 by omega,ve p h h]
      omega
    have hw : weight r i ∣ L r := Finset.dvd_lcm hi
    change entry r i i * ((2*i+1) * _) = _
    rw [← Nat.mul_assoc,hx,← mul_pow, Nat.mul_div_cancel' hw]
  let G := (rows r).gcd c
  change G=K
  have gd (i : ℕ) (hi : i∈rows r) : G ∣ c i := Finset.gcd_dvd hi
  have gcommon (i : ℕ) (hi : i∈rows r) : entry r i i * G ∣ L r^2 :=
    (prod_eq i hi) ▸ (Nat.mul_dvd_mul dvd_rfl (gd i hi))
  have gL : G ∣ L r^2 := (dvd_mul_left G _).trans (gcommon r (row.mpr le_rfl))
  have mg : M r ∣ L r^2/G := by
    rw [← diagonalEq]
    apply Finset.lcm_dvd
    intro i hi
    exact (Nat.dvd_div_iff_mul_dvd gL).mpr (by simpa only [Nat.mul_comm G] using gcommon i hi)
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mul_dvd_mul_left hm
    rw [hK]; simpa only [Nat.mul_comm G] using (Nat.dvd_div_iff_mul_dvd gL).mp mg
  · apply Finset.dvd_gcd
    intro i hi
    have d : entry r i i ∣ M r := by rw [← diagonalEq]; exact Finset.dvd_lcm hi
    apply Nat.dvd_of_mul_dvd_mul_left (ep (row.mp hi) (row.mp hi))
    rw [prod_eq i hi,← hK]
    exact Nat.mul_dvd_mul d dvd_rfl
end HilbertDiagonalAux

theorem solution (n : ℕ) (hn : 2≤n) :
    let r := n-1
    let s := Finset.range n
    let A (i : ℕ) := n * r.choose i * (n+i).choose i
    let E (ij : ℕ × ℕ) := (ij.1+ij.2+1) * (n+ij.1).choose (r-ij.2) *
      (n+ij.2).choose (r-ij.1) * ((ij.1+ij.2).choose ij.1)^2
    let L := s.lcm A
    let M := (s ×ˢ s).lcm E
    let D := s.lcm (fun i => E (i,i))
    let G := s.gcd (fun i => (2*i+1)*(L/A i)^2)
    D=M ∧ G=(if (2*n-1).Prime then 2*n-1 else 1) ∧ (IsSquare D ↔ ¬(2*n-1).Prime) := by
  have prev := inverse_hilbert_lcm_square_iff_composite n hn
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have hw : HilbertDiagonalAux.weight r = (fun i : ℕ => (r+1)*r.choose i*(r+1+i).choose i) := rfl
  have lin : 2*(r+1)-1=2*r+1 := by omega
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,lin] at prev ⊢
  have old : HilbertDiagonalAux.M r * (if (2*r+1).Prime then 2*r+1 else 1) = HilbertDiagonalAux.L r^2
      ∧ (IsSquare (HilbertDiagonalAux.M r) ↔ ¬(2*r+1).Prime) := by
    simpa only [HilbertDiagonalAux.M,HilbertDiagonalAux.L,HilbertDiagonalAux.rows,
      HilbertDiagonalAux.entry,hw] using prev
  have d := HilbertDiagonalAux.diagonalEq r
  have sq := old.2
  rw [← d] at sq
  have result := And.intro d (And.intro (HilbertDiagonalAux.complementary old.1) sq)
  simpa only [HilbertDiagonalAux.D,HilbertDiagonalAux.M,HilbertDiagonalAux.L,HilbertDiagonalAux.rows,
    HilbertDiagonalAux.entry,hw] using result
