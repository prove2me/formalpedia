-- Prove2me | solution 1 for AlmostLinSubsetSum.Main.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T02:35:30.260636+00:00
-- url     : https://prove2.me/submissions/6d0be2fb-4308-4301-92d7-62cf73b270e9

import Definitions.hex_66.hex_8f.Def_AlmostLinSubsetSum_Main_Basic

open AlmostLinSubsetSum.Main
open scoped BigOperators

set_option autoImplicit false

private def degree {ι : Type*} [Fintype ι] (v : ι → ℕ) : ℕ := ∑ i, v i

private def weight {ι G : Type*} [Fintype ι] [AddCommMonoid G]
    (a : ι → G) (v : ι → ℕ) : G := ∑ i, v i • a i

private lemma degree_add {ι : Type*} [Fintype ι] (v w : ι → ℕ) :
    degree (v + w) = degree v + degree w := by
  simp [degree, Finset.sum_add_distrib]

private lemma weight_add {ι G : Type*} [Fintype ι] [AddCommMonoid G]
    (a : ι → G) (v w : ι → ℕ) : weight a (v + w) = weight a v + weight a w := by
  simp [weight, add_nsmul, Finset.sum_add_distrib]

private lemma degree_mono {ι : Type*} [Fintype ι] {v w : ι → ℕ} (h : v ≤ w) :
    degree v ≤ degree w :=
  Finset.sum_le_sum (fun i _ => h i)

private lemma le_degree {ι : Type*} [Fintype ι] (v : ι → ℕ) (i : ι) : v i ≤ degree v :=
  Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma kFold_succ {G : Type*} [AddCommMonoid G] {A : Set G} {k : ℕ} {x : G} :
    x ∈ kFold (k + 1) A ↔ ∃ y ∈ A, ∃ z ∈ kFold k A, y + z = x := by
  change (∃ f : Fin (k + 1) → G, (∀ i, f i ∈ A) ∧ ∑ i, f i = x) ↔ _
  constructor
  · rintro ⟨f, hf, hsum⟩
    refine ⟨f 0, hf 0, ∑ i : Fin k, f i.succ, ⟨fun i => f i.succ, fun i => hf i.succ, rfl⟩, ?_⟩
    simpa only [Fin.sum_univ_succ] using hsum
  · rintro ⟨y, hy, z, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨Fin.cons y f, ?_, by simp [Fin.sum_univ_succ]⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa
    · simpa using hf j

private lemma weight_mem {ι G : Type*} [Fintype ι] [AddCommMonoid G]
    (a : ι → G) (v : ι → ℕ) :
    weight a v ∈ kFold (degree v) (Set.range a) := by
  classical
  generalize hd : degree v = k
  induction k generalizing v with
  | zero =>
    have hv : v = 0 := funext fun i => Nat.eq_zero_of_le_zero (hd ▸ le_degree v i)
    subst v
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [weight]⟩
  | succ k ih =>
    have hex : ∃ i, 0 < v i := by
      by_contra! h
      have hz : v = 0 := funext fun i => Nat.eq_zero_of_le_zero (h i)
      simp [degree, hz] at hd
    obtain ⟨i, hi⟩ := hex
    let u : ι → ℕ := fun j => v j - Pi.single (M := fun _ => ℕ) i 1 j
    have hu : Pi.single i 1 + u = v := by
      funext j
      by_cases hj : j = i
      · subst j
        simpa [u] using (Nat.add_sub_of_le (show 1 ≤ v i by omega))
      · simp [u, Pi.single, hj]
    have hsingle : degree (Pi.single i (1 : ℕ)) = 1 := by simp [degree]
    have hdu : degree u = k := by
      have h := degree_add (Pi.single i 1) u
      rw [hu, hd, hsingle] at h
      omega
    apply kFold_succ.mpr
    refine ⟨a i, Set.mem_range_self i, weight a u, ih u hdu, ?_⟩
    calc
      a i + weight a u = weight a (Pi.single i 1) + weight a u := by
        congr 1
        symm
        simp [weight, Pi.single_apply]
      _ = weight a v := by rw [← weight_add, hu]

private lemma exists_weights {ι G : Type*} [Fintype ι] [AddCommMonoid G]
    (a : ι → G) {k : ℕ} {x : G} (hx : x ∈ kFold k (Set.range a)) :
    ∃ v : ι → ℕ, degree v = k ∧ weight a v = x := by
  classical
  induction k generalizing x with
  | zero =>
    obtain ⟨f, _, hsum⟩ := hx
    exact ⟨0, by simp [degree], by simpa [weight] using hsum⟩
  | succ k ih =>
    obtain ⟨_, ⟨i, rfl⟩, z, hz, rfl⟩ := kFold_succ.mp hx
    obtain ⟨v, hv, rfl⟩ := ih hz
    refine ⟨Pi.single i 1 + v, ?_, ?_⟩
    · rw [degree_add, hv]
      simp [degree, Nat.add_comm]
    · rw [weight_add]
      congr 1
      simp [weight, Pi.single_apply]

private lemma kFold_mono_length {G : Type*} [AddCommMonoid G] {A : Set G}
    (h0 : 0 ∈ A) {j k : ℕ} (hjk : j ≤ k) : kFold j A ⊆ kFold k A := by
  induction hjk with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro x hx
    exact kFold_succ.mpr ⟨0, h0, x, ih hx, zero_add x⟩


private def repKey {ι : Type*} [Fintype ι] (v : ι → ℕ) : ℕ ×ₗ Lex (ι → ℕ) :=
  toLex (degree v, toLex v)

private lemma repKey_inj {ι : Type*} [Fintype ι] :
    Function.Injective (repKey (ι := ι)) :=
  fun _ _ h => congrArg (fun p : ℕ ×ₗ Lex (ι → ℕ) => ofLex (ofLex p).2) h

private def Canonical {ι G : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
    [AddCommMonoid G] (a : ι → G) (v : ι → ℕ) : Prop :=
  ∀ w : ι → ℕ, weight a w = weight a v → repKey v ≤ repKey w

private lemma canonical_exists {ι G : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
    [AddCommMonoid G] (a : ι → G) {k : ℕ} {x : G} (hx : x ∈ kFold k (Set.range a)) :
    ∃ v : ι → ℕ, degree v ≤ k ∧ weight a v = x ∧ Canonical a v := by
  classical
  obtain ⟨w, hw, hwx⟩ := exists_weights a hx
  let reps := ((Fintype.piFinset fun _ : ι => Finset.range (k + 1)).filter
    fun v => degree v ≤ k ∧ weight a v = x).image repKey
  have hmem (u : ι → ℕ) :
      repKey u ∈ reps ↔ degree u ≤ k ∧ weight a u = x := by
    simp only [reps, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨v, ⟨_, hv, hvx⟩, e⟩
      have hvu : v = u := repKey_inj e
      subst v
      exact ⟨hv, hvx⟩
    · rintro ⟨hu, hux⟩
      exact ⟨u, ⟨fun i => Nat.lt_succ_of_le ((le_degree u i).trans hu), hu, hux⟩, rfl⟩
  have hn : reps.Nonempty := ⟨repKey w, (hmem w).2 ⟨hw.le, hwx⟩⟩
  obtain ⟨v, _, hvkey⟩ := Finset.mem_image.mp (reps.min'_mem hn)
  have hv := (hmem v).1 (hvkey ▸ reps.min'_mem hn)
  refine ⟨v, hv.1, hv.2, fun u hwt => ?_⟩
  by_cases hdeg : degree u ≤ k
  · rw [hvkey]
    exact Finset.min'_le reps _ ((hmem u).2 ⟨hdeg, hwt.trans hv.2⟩)
  · exact (Prod.Lex.lt_iff.mpr (Or.inl (hv.1.trans_lt (lt_of_not_ge hdeg)))).le

private lemma canonical_sub {ι G : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
    [AddCommMonoid G] {a : ι → G} {v w : ι → ℕ}
    (hv : Canonical a v) (hw : w ≤ v) : Canonical a w := by
  intro u hwt
  let r : ι → ℕ := fun i => v i - w i
  have hwr : w + r = v := by
    funext i
    exact Nat.add_sub_of_le (hw i)
  have ht : weight a (u + r) = weight a v := by
    rw [weight_add, hwt, ← weight_add, hwr]
  apply le_of_not_gt
  intro hlt
  have hlt' : repKey (u + r) < repKey (w + r) := by
    apply Prod.Lex.lt_iff.mpr
    rcases Prod.Lex.lt_iff.mp hlt with hdeg | ⟨hdeg, hlex⟩
    · left
      change degree (u + r) < degree (w + r)
      change degree u < degree w at hdeg
      rw [degree_add, degree_add]
      exact Nat.add_lt_add_right hdeg _
    · right
      refine ⟨?_, ?_⟩
      · change degree (u + r) = degree (w + r)
        rw [degree_add, degree_add, show degree u = degree w from hdeg]
      · change toLex (u + r) < toLex (w + r)
        obtain ⟨i, hi, hi'⟩ := hlex
        exact ⟨i, fun j hj => congrArg (· + r j) (hi j hj), Nat.add_lt_add_right hi' _⟩
  rw [hwr] at hlt'
  exact (not_lt_of_ge (hv (u + r) ht)) hlt'

private lemma canonical_unique {ι G : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
    [AddCommMonoid G] {a : ι → G} {v w : ι → ℕ} (hv : Canonical a v)
    (hw : Canonical a w) (ht : weight a v = weight a w) : v = w :=
  repKey_inj (le_antisymm (hv w ht.symm) (hw v ht))

private lemma canonical_box_card {ι G : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
    [AddCommMonoid G] {a : ι → G} {v : ι → ℕ}
    (hv : Canonical a v) (k : ℕ) (hk : degree v ≤ k)
    (hfin : (kFold k (Set.range a)).Finite) (h0 : 0 ∈ Set.range a) :
    (∏ i, (v i + 1)) ≤ (kFold k (Set.range a)).ncard := by
  classical
  let choices := Fintype.piFinset fun i : ι => Finset.range (v i + 1)
  have hchoices : ∀ u ∈ choices, u ≤ v := by
    intro u hu i
    simp only [choices, Fintype.mem_piFinset, Finset.mem_range] at hu
    exact Nat.le_of_lt_succ (hu i)
  have hmaps : ∀ u ∈ (choices : Set (ι → ℕ)), weight a u ∈ kFold k (Set.range a) := by
    intro u hu
    exact kFold_mono_length h0 ((degree_mono (hchoices u hu)).trans hk) (weight_mem a u)
  have hinj : Set.InjOn (weight a) (choices : Set (ι → ℕ)) := by
    intro x hx y hy hxy
    exact canonical_unique (canonical_sub hv (hchoices x hx))
      (canonical_sub hv (hchoices y hy)) hxy
  have h := Set.ncard_le_ncard_of_injOn (weight a) hmaps hinj hfin
  rw [Set.ncard_coe_finset] at h
  simpa only [choices, Fintype.card_piFinset, Finset.card_range] using h

private lemma lower_box_prod {ι : Type*} [Fintype ι] (v : ι → ℕ) (b : ℕ) :
    (b + 1) ^ (Finset.univ.filter (fun i => b ≤ v i)).card ≤ ∏ i, (v i + 1) := by
  classical
  let s := Finset.univ.filter fun i => b ≤ v i
  calc
    (b + 1) ^ s.card = ∏ _i ∈ s, (b + 1) := by simp
    _ ≤ ∏ i ∈ s, (v i + 1) := by
      apply Finset.prod_le_prod (by simp)
      intro i hi
      exact Nat.succ_le_succ (Finset.mem_filter.mp hi).2
    _ ≤ ∏ i, (v i + 1) :=
      Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) (by simp)

private lemma square_le_two_pow (q : ℕ) (hq : 4 ≤ q) : q ^ 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    have hsq : (q + 1) ^ 2 ≤ q ^ 2 * 2 := by
      have hm := Nat.mul_le_mul_left q (show 3 ≤ q by omega)
      nlinarith
    exact hsq.trans (Nat.mul_le_mul_right _ ih)

private def compress (m n : ℕ) : ℕ := if m ≤ n then m + (n - m) / 4 else n

private lemma compress_le (m n : ℕ) : compress m n ≤ n := by
  unfold compress
  split <;> omega

private lemma compress_ge_iff (m n : ℕ) : m ≤ compress m n ↔ m ≤ n := by
  unfold compress
  split <;> omega

private lemma compress_degree {ι : Type*} [Fintype ι] (m k : ℕ) (v : ι → ℕ)
    (hv : degree v ≤ k) (hs : 4 * m * (Finset.univ.filter (fun i => 1 ≤ v i)).card ≤ k) :
    degree (fun i => compress m (v i)) ≤ k / 2 := by
  classical
  have hp (i : ι) : 4 * compress m (v i) ≤ v i + if 1 ≤ v i then 4 * m else 0 := by
    unfold compress
    split <;> split <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul] at hsum
  change 4 * degree (fun i => compress m (v i)) ≤
    degree v + 4 * ((Finset.univ.filter (fun i => 1 ≤ v i)).card * m) at hsum
  rw [show 4 * ((Finset.univ.filter (fun i => 1 ≤ v i)).card * m) =
    4 * m * (Finset.univ.filter (fun i => 1 ≤ v i)).card by ring] at hsum
  omega

private lemma compress_bounds {ι : Type*} [Fintype ι] (D q k : ℕ)
    (hq : 16 * D + 4 ≤ q) (hk : 2 ^ (2 * q) ≤ k + 1)
    (v : ι → ℕ) (hv : degree v ≤ k)
    (hbox : (∏ i, (v i + 1)) ≤ 2 ^ ((2 * q + 2) * D)) :
    degree (fun i => compress (2 ^ q) (v i)) ≤ k / 2 ∧
      (Finset.univ.filter (fun i => 2 ^ q ≤ v i)).card ≤ 4 * D := by
  classical
  let s := (Finset.univ.filter (fun i => 1 ≤ v i)).card
  let l := (Finset.univ.filter (fun i => 2 ^ q ≤ v i)).card
  have hsPow : 2 ^ s ≤ 2 ^ ((2 * q + 2) * D) := (lower_box_prod v 1).trans hbox
  have hs : s ≤ (2 * q + 2) * D := by
    by_contra! h
    exact (not_lt_of_ge hsPow) (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)) h)
  have hlPow : 2 ^ (q * l) ≤ 2 ^ ((2 * q + 2) * D) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (Nat.le_succ (2 ^ q)) l).trans ((lower_box_prod v (2 ^ q)).trans hbox)
  have hl : q * l ≤ (2 * q + 2) * D := by
    by_contra! h
    exact (not_lt_of_ge hlPow) (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ)) h)
  have hq1 : 1 ≤ q := by omega
  have hl' : l ≤ 4 * D := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < q)
    calc
      q * l ≤ (2 * q + 2) * D := hl
      _ ≤ q * (4 * D) := by
        have hineq : 2 * q + 2 ≤ 4 * q := by omega
        calc
          (2 * q + 2) * D ≤ (4 * q) * D := Nat.mul_le_mul_right _ hineq
          _ = q * (4 * D) := by ring
  refine ⟨compress_degree _ k v hv ?_, hl'⟩
  have hm : 4 * s + 1 ≤ 2 ^ q := by
    apply le_trans _ (square_le_two_pow q (by omega))
    have h1 := Nat.mul_le_mul_left q (show 16 * D + 4 ≤ q from hq)
    have h2 := Nat.mul_le_mul_left D hq1
    nlinarith
  have hm2 : (2 ^ q : ℕ) * 2 ^ q ≤ k + 1 := by
    simpa [pow_mul, pow_two, Nat.mul_comm] using hk
  have hmul := Nat.mul_le_mul_right (2 ^ q) hm
  have hp : 0 < (2 ^ q : ℕ) := by positivity
  change 4 * 2 ^ q * s ≤ k
  nlinarith

private lemma compress_card {ι G : Type*} [Fintype ι] [LinearOrder ι] [WellFoundedLT ι]
    [AddCommMonoid G] (a : ι → G) (h0 : 0 ∈ Set.range a) (D q k : ℕ)
    (hq : 16 * D + 4 ≤ q) (hk : 2 ^ (2 * q) ≤ k + 1)
    (hbig : (kFold k (Set.range a)).Finite) (hsmall : (kFold (k / 2) (Set.range a)).Finite)
    (hcard : (kFold k (Set.range a)).ncard ≤ 2 ^ ((2 * q + 2) * D)) :
    (kFold k (Set.range a)).ncard ≤ 4 ^ (4 * D) * (kFold (k / 2) (Set.range a)).ncard := by
  classical
  let m : ℕ := 2 ^ q
  let big := hbig.toFinset
  let small := hsmall.toFinset
  have hchoice : ∀ x ∈ big, ∃ v : ι → ℕ, degree v ≤ k ∧ weight a v = x ∧ Canonical a v :=
    fun _ hx => canonical_exists a (hbig.mem_toFinset.mp hx)
  choose v hdeg hweight hcan using hchoice
  let repr : G → (ι → ℕ) := fun x => if hx : x ∈ big then v x hx else 0
  have hrepr (x : G) (hx : x ∈ big) : repr x = v x hx := dif_pos hx
  let packed (x : G) (i : ι) : ℕ := compress m (repr x i)
  let f (x : G) : G := weight a (packed x)
  have hbounds (x : G) (hx : x ∈ big) :
      degree (packed x) ≤ k / 2 ∧ (Finset.univ.filter (fun i => m ≤ repr x i)).card ≤ 4 * D := by
    simp only [packed, hrepr x hx]
    apply compress_bounds D q k hq hk _ (hdeg x hx)
    exact (canonical_box_card (hcan x hx) k (hdeg x hx) hbig h0).trans hcard
  have hmap (x : G) (hx : x ∈ big) : f x ∈ small := by
    apply hsmall.mem_toFinset.mpr
    exact kFold_mono_length h0 (hbounds x hx).1 (weight_mem a (packed x))
  have hpcan (x : G) (hx : x ∈ big) : Canonical a (packed x) := by
    apply canonical_sub (hcan x hx)
    intro i
    rw [← hrepr x hx]
    exact compress_le _ _
  have hfiber (y : G) : (big.filter fun x => f x = y).card ≤ 4 ^ (4 * D) := by
    let fiber := big.filter fun x => f x = y
    change fiber.card ≤ _
    by_cases hn : fiber.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hn
      have hx₀' := Finset.mem_filter.mp hx₀
      let heavy := Finset.univ.filter (fun i => m ≤ repr x₀ i)
      let codes := Fintype.piFinset fun i : ι => Finset.range (if i ∈ heavy then 4 else 1)
      let code (x : G) (i : ι) := if i ∈ heavy then (repr x i - m) % 4 else 0
      have hcodes (x : G) (_hx : x ∈ fiber) : code x ∈ codes := by
        simp only [codes, Fintype.mem_piFinset, Finset.mem_range, code]
        intro i
        split <;> omega
      have hinj : Set.InjOn code (fiber : Set G) := by
        intro x hx z hz he
        have hx' := Finset.mem_filter.mp hx
        have hz' := Finset.mem_filter.mp hz
        have heq (u : G) (hu : u ∈ fiber) : packed u = packed x₀ :=
          canonical_unique (hpcan u (Finset.mem_filter.mp hu).1) (hpcan x₀ hx₀'.1)
            ((Finset.mem_filter.mp hu).2.trans hx₀'.2.symm)
        have hu : repr x = repr z := by
          funext i
          have hxpack := congrFun (heq x hx) i
          have hzpack := congrFun (heq z hz) i
          have hxheavy : m ≤ repr x i ↔ m ≤ repr x₀ i := by
            change compress m (repr x i) = compress m (repr x₀ i) at hxpack
            rw [← compress_ge_iff m (repr x i), hxpack, compress_ge_iff]
          have hzheavy : m ≤ repr z i ↔ m ≤ repr x₀ i := by
            change compress m (repr z i) = compress m (repr x₀ i) at hzpack
            rw [← compress_ge_iff m (repr z i), hzpack, compress_ge_iff]
          have hpack : compress m (repr x i) = compress m (repr z i) :=
            hxpack.trans hzpack.symm
          have hrem := congrFun he i
          by_cases hi : i ∈ heavy
          · have hi' : m ≤ repr x₀ i := (Finset.mem_filter.mp hi).2
            have hxlarge := hxheavy.mpr hi'
            have hzlarge := hzheavy.mpr hi'
            simp only [code, if_pos hi] at hrem
            simp only [compress, if_pos hxlarge, if_pos hzlarge] at hpack
            omega
          · have hi' : ¬m ≤ repr x₀ i := by simpa [heavy] using hi
            simpa [compress, if_neg (hxheavy.not.mpr hi'), if_neg (hzheavy.not.mpr hi')] using hpack
        have hm : weight a (repr x) = weight a (repr z) := congrArg (weight a) hu
        rwa [hrepr x hx'.1, hrepr z hz'.1, hweight x hx'.1, hweight z hz'.1] at hm
      have hcc : codes.card = 4 ^ heavy.card := by
        simp [codes, Fintype.card_piFinset]
      calc
        fiber.card ≤ codes.card := Finset.card_le_card_of_injOn code hcodes hinj
        _ = 4 ^ heavy.card := hcc
        _ ≤ 4 ^ (4 * D) := Nat.pow_le_pow_right (by decide) (hbounds x₀ hx₀'.1).2
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  rw [Set.ncard_eq_toFinset_card _ hbig, Set.ncard_eq_toFinset_card _ hsmall]
  change big.card ≤ 4 ^ (4 * D) * small.card
  calc
    big.card = ∑ y ∈ small, (big.filter fun x => f x = y).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _y ∈ small, 4 ^ (4 * D) := Finset.sum_le_sum fun y _ => hfiber y
    _ = 4 ^ (4 * D) * small.card := by simp [Nat.mul_comm]

private lemma sumset_in_box {d : ℕ} (N : Fin d → ℕ) (A : Set (Fin d → ℤ))
    (hA : ∀ x ∈ A, ∀ j, |x j| ≤ (N j : ℤ)) (k : ℕ) :
    ∃ B : Finset (Fin d → ℤ), kFold k A ⊆ (B : Set (Fin d → ℤ)) ∧
      B.card ≤ (k + 1) ^ d * ∏ j, (2 * N j + 1) := by
  classical
  let b (j : Fin d) : ℤ := (k : ℤ) * (N j : ℤ)
  let B := Fintype.piFinset fun j => Finset.Icc (-b j) (b j)
  refine ⟨B, ?_, ?_⟩
  · rintro x ⟨xs, hxs, rfl⟩
    change (∑ i, xs i) ∈ B
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc, Finset.sum_apply, ← abs_le]
    intro j
    calc
      |∑ i : Fin k, xs i j| ≤ ∑ i : Fin k, |xs i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, (N j : ℤ) := Finset.sum_le_sum fun i _ => hA (xs i) (hxs i) j
      _ = b j := by simp [b]
  · have hcard (j : Fin d) : (Finset.Icc (-b j) (b j)).card = 2 * k * N j + 1 := by
      rw [Int.card_Icc]
      have h : b j + 1 - -b j = (↑(2 * k * N j + 1) : ℤ) := by
        push_cast
        simp only [b]
        ring
      rw [h, Int.toNat_natCast]
    simp only [B, Fintype.card_piFinset, hcard]
    calc
      (∏ j, (2 * k * N j + 1)) ≤ ∏ j, ((k + 1) * (2 * N j + 1)) := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i _
        calc
          2 * k * N i + 1 ≤ 2 * k * N i + (k + (2 * N i + 1)) := by omega
          _ = (k + 1) * (2 * N i + 1) := by ring
      _ = (k + 1) ^ d * ∏ j, (2 * N j + 1) := by simp [Finset.prod_mul_distrib]

private lemma rpow_nat_scale (M : ℕ) (δ : ℝ) (hM : 1 ≤ δ * M) {a : ℝ} (ha : 1 ≤ a) :
    a ≤ (a ^ δ) ^ M := by
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ a)]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha hM

theorem solution :
    ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (2 * d) →
    ∃ C : ℝ, 0 < C ∧ ∃ Wmin : ℕ,
    ∀ N : Fin d → ℕ, (∀ j, 1 ≤ N j) → Wmin ≤ ∏ j, (2 * N j + 1) →
    ∀ S : Set (Fin d → ℤ), (∀ x ∈ S, ∀ j, |x j| ≤ (N j : ℤ)) → (0 : Fin d → ℤ) ∈ S →
      ((kFold ⌊((∏ j, (2 * N j + 1) : ℕ) : ℝ) ^ (ε / 3)⌋₊ S).ncard : ℝ) ≤
        C * (kFold (⌊((∏ j, (2 * N j + 1) : ℕ) : ℝ) ^ (ε / 3)⌋₊ / 2) S).ncard := by
  classical
  intro d _ ε hε _
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / δ)
  have hM' : 1 ≤ δ * (M : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hM
  let D := M + d
  let qmin := 16 * D + 4
  let threshold : ℕ := 2 ^ (2 * qmin)
  refine ⟨((4 ^ (4 * D) : ℕ) : ℝ), by positivity, threshold ^ M, ?_⟩
  intro N _ hw S hS h0
  let W := ∏ j, (2 * N j + 1)
  let k := ⌊(W : ℝ) ^ δ⌋₊
  have hW : 1 ≤ W := by
    dsimp [W]
    exact Finset.one_le_prod' (fun i _ => by omega)
  have hkr : (threshold : ℝ) ≤ (W : ℝ) ^ δ := by
    have h : ((threshold : ℝ) ^ M) ≤ (W : ℝ) := by exact_mod_cast hw
    have hp := Real.rpow_le_rpow (show 0 ≤ (threshold : ℝ) ^ M by positivity) h hδ.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (threshold : ℝ)), mul_comm] at hp
    have hT : (1 : ℝ) ≤ (threshold : ℝ) := by
      exact_mod_cast (show 1 ≤ threshold from Nat.one_le_pow _ _ (by decide))
    exact (show (threshold : ℝ) ≤ (threshold : ℝ) ^ (δ * M) by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT hM').trans hp
  have hkmin : threshold ≤ k := (Nat.le_floor_iff (by positivity)).2 hkr
  let q := Nat.log 2 (k + 1) / 2
  have hqmin : qmin ≤ q := by
    have hlog : 2 * qmin ≤ Nat.log 2 (k + 1) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (hkmin.trans (Nat.le_succ _))
    omega
  have hqlo : 2 ^ (2 * q) ≤ k + 1 :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)).trans
      (Nat.pow_log_le_self _ (by omega))
  have hqhi : k + 1 ≤ 2 ^ (2 * q + 2) := by
    apply (Nat.lt_pow_succ_log_self (b := 2) (by decide) (k + 1)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    change Nat.log 2 (k + 1) + 1 ≤ 2 * (Nat.log 2 (k + 1) / 2) + 2
    omega
  have hWM : W ≤ (k + 1) ^ M := by
    have h := Nat.lt_floor_add_one ((W : ℝ) ^ δ)
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (W : ℝ) ^ δ) h.le M
    have hfinal := (rpow_nat_scale M δ hM' (by exact_mod_cast hW)).trans hpow
    exact_mod_cast hfinal
  obtain ⟨B, hB, hBc⟩ := sumset_in_box N S hS k
  have hlarge : (kFold k S).Finite := B.finite_toSet.subset hB
  have hsmall : (kFold (k / 2) S).Finite :=
    hlarge.subset (kFold_mono_length h0 (Nat.div_le_self _ _))
  have hcard : (kFold k S).ncard ≤ 2 ^ ((2 * q + 2) * D) := calc
    (kFold k S).ncard ≤ B.card := by simpa using Set.ncard_le_ncard hB B.finite_toSet
    _ ≤ (k + 1) ^ d * W := hBc
    _ ≤ (k + 1) ^ D := by
      rw [show D = d + M by omega, pow_add]
      exact Nat.mul_le_mul_left _ hWM
    _ ≤ 2 ^ ((2 * q + 2) * D) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hqhi D
  obtain ⟨B₁, hB₁, _⟩ := sumset_in_box N S hS 1
  have hf : S.Finite := by
    refine B₁.finite_toSet.subset fun x hx => hB₁ ?_
    exact ⟨fun _ => x, fun _ => hx, by simp⟩
  let _ : Fintype ↥S := hf.fintype
  let e := Fintype.equivFin ↥S
  let a (i : Fin (Fintype.card ↥S)) : Fin d → ℤ := e.symm i
  have hrange : Set.range a = S := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [a]⟩
  have h := compress_card a (by simpa only [hrange] using h0) D q k hqmin hqlo
    (by simpa only [hrange] using hlarge) (by simpa only [hrange] using hsmall)
    (by simpa only [hrange] using hcard)
  rw [hrange] at h
  change ((kFold k S).ncard : ℝ) ≤ ((4 ^ (4 * D) : ℕ) : ℝ) * (kFold (k / 2) S).ncard
  exact_mod_cast h
