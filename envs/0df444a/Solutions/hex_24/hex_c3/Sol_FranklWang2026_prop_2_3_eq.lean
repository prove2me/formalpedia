-- Prove2me | solution 1 for FranklWang2026.prop_2_3_eq
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:55:08.666823+00:00
-- url     : https://prove2.me/submissions/ddffe6da-5dc8-47d6-a528-b601f49f55f8

import Theorems.hex_ae.hex_8f.Thm_FranklWang2026_brace_daykin
import Theorems.hex_81.hex_59.Thm_FranklWang2026_cross_union_bound
import Theorems.hex_39.hex_f9.Thm_FranklWang2026_observation_2_4
import Theorems.hex_93.hex_1d.Thm_FranklWang2026_prop_2_5

open Finset FranklWang2026

namespace HoleRigidity
variable {α : Type*} [Fintype α] [DecidableEq α] {F : Finset (Finset α)}

private lemma forbidden (h : IsRUnion 4 F) {A B C D : Finset α}
    (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hd : D ∈ F) : A ∪ B ∪ C ∪ D ≠ univ := by
  have hf := h {A,B,C,D} (by intro S hs; simp at hs; grind) (by simp) (by
    have := card_insert_le A {B,C,D}
    have := card_insert_le B {C,D}
    have := card_insert_le C {D}
    simp only [card_singleton] at *
    omega)
  simpa only [sup_insert, sup_singleton, id_eq, sup_eq_union, union_assoc] using hf

private def proj (F : Finset (Finset α)) (i : α) (X : Finset α) :=
  (F.filter (fun A => i ∈ A)).image (· ∩ X)

omit [Fintype α] in
private lemma mem_proj {i : α} {X V : Finset α} :
    V ∈ proj F i X ↔ ∃ A ∈ F, i ∈ A ∧ A ∩ X = V := by
  simp [proj, and_assoc]

omit [Fintype α] in
private lemma sub {i : α} {X V : Finset α} (h : V ∈ proj F i X) : V ⊆ X := by
  obtain ⟨A,_,_,rfl⟩ := mem_proj.mp h
  exact inter_subset_right

omit [Fintype α] in
private lemma pne (hcov : IsCovering F) (i : α) (X : Finset α) : (proj F i X).Nonempty := by
  obtain ⟨A,ha,hia⟩ := hcov i
  exact ⟨_,mem_proj.mpr ⟨A,ha,hia,rfl⟩⟩

private lemma recover {H X A : Finset α} {i : α} (hh : IsHole F H) (hi : i ∈ H)
    (hx : H ∪ X = univ) (ha : A ∈ F) (hia : i ∈ A) : insert i (A ∩ X) = A := by
  have unique := card_le_one.mp (hh.2 A ha) i (mem_inter.mpr ⟨hia,hi⟩)
  ext j
  have hj : j ∈ H ∪ X := hx.symm ▸ mem_univ j
  simp only [mem_inter, mem_insert, mem_union] at *
  grind

private lemma lower {H X : Finset α} {i : α} (hh : IsHole F H) (hi : i ∈ H)
    (hx : H ∪ X = univ) : minDeg F ≤ (proj F i X).card := by
  have he : (proj F i X).card = deg F i := by
    apply card_image_of_injOn
    intro A ha B hb hab
    obtain ⟨ha,hia⟩ := mem_filter.mp ha
    obtain ⟨hb,hib⟩ := mem_filter.mp hb
    exact (recover hh hi hx ha hia).symm.trans ((congrArg (insert i) hab).trans (recover hh hi hx hb hib))
  rw [he]
  exact ciInf_le' (deg F) i

private lemma twoWitness (H21 : CitedThm21 α) (hcov : IsCovering F) (h4 : IsRUnion 4 F)
    {H : Finset α} (hh : IsHole F H) (hc : H.card = 3)
    (he : (minDeg F : ℝ) = 2 ^ ((Fintype.card α : ℤ) - 5)) :
    ∃ A ∈ F, ∃ B ∈ F, ∃ C ∈ F, (A ∪ B ∪ C).card + 2 = Fintype.card α := by
  by_contra! hn
  have ht (A : Finset α) (ha : A ∈ F) (B : Finset α) (hb : B ∈ F) (C : Finset α) (hc : C ∈ F) :
      (A ∪ B ∪ C).card + 3 ≤ Fintype.card α := by
    have hne : A ∪ B ∪ C ≠ univ := fun e => forbidden h4 ha hb hc ha (by simp [e])
    obtain ⟨x,hx⟩ := nonempty_of_ne_empty (show univ \ (A ∪ B ∪ C) ≠ ∅ by simpa using hne)
    obtain ⟨E,hE,hxE⟩ := hcov x
    have hlt := card_lt_card (show A ∪ B ∪ C ⊂ A ∪ B ∪ C ∪ E from
      ⟨subset_union_left, fun h => (mem_sdiff.mp hx).2 (h (mem_union_right _ hxE))⟩)
    have hlu := card_lt_card (show A ∪ B ∪ C ∪ E ⊂ univ from
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, forbidden h4 ha hb hc hE⟩)
    rw [card_univ] at hlu
    specialize hn A ha B hb C hc
    omega
  obtain ⟨i,j,k,_,_,_,hijk⟩ := card_eq_three.mp hc
  let X := univ \ H
  have hX : H ∪ X = univ := by simp [X]
  have hcard : X.card + 3 = Fintype.card α := by
    simpa only [hc,card_univ] using card_sdiff_add_card_eq_card (subset_univ H)
  have cross : ∀ A ∈ proj F i X, ∀ B ∈ proj F j X, ∀ C ∈ proj F k X,
      (A ∪ B ∪ C).card + 3 ≤ X.card := by
    intro A ha B hb C hc
    obtain ⟨U,hu,hi,rfl⟩ := mem_proj.mp ha
    obtain ⟨V,hv,hj,rfl⟩ := mem_proj.mp hb
    obtain ⟨W,hw,hk,rfl⟩ := mem_proj.mp hc
    have huvw : (U ∩ X ∪ V ∩ X ∪ W ∩ X) ∪ H = U ∪ V ∪ W := by
      ext y
      simp only [X, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      grind
    have hd : Disjoint (U ∩ X ∪ V ∩ X ∪ W ∩ X) H := by
      simp [X,disjoint_left]
      grind
    have heq := card_union_of_disjoint hd
    rw [huvw] at heq
    have := ht U hu V hv W hw
    omega
  obtain ⟨A,hA,hmax⟩ := exists_max_image (proj F i X) card (pne hcov i X)
  obtain ⟨B,hB⟩ := pne hcov j X
  obtain ⟨C,hC⟩ := pne hcov k X
  have hlt : A.card < X.card := by
    have := cross A hA B hB C hC
    have := card_le_card (show A ⊆ A ∪ B ∪ C from subset_union_left.trans subset_union_left)
    omega
  obtain ⟨x,hx⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hnew : insert x A ∉ proj F i X := fun h => by
    have := hmax _ h
    rw [card_insert_of_notMem hx.2] at this
    omega
  have hb := H21 X (insert (insert x A) (proj F i X)) (proj F j X) (proj F k X)
    (by intro U h; rcases mem_insert.mp h with rfl|hu; exact insert_subset hx.1 (sub hA); exact sub hu)
    (fun _ h => sub h) (fun _ h => sub h) (by
      intro U hu V hv W hw
      rcases mem_insert.mp hu with rfl|h
      · rw [insert_union, insert_union]
        have := card_insert_le x (A ∪ V ∪ W)
        have := cross A hA V hv W hw
        omega
      · have := cross U h V hv W hw
        omega)
  have hi := lower hh (show i ∈ H by simp [hijk]) hX
  have hj := lower hh (show j ∈ H by simp [hijk]) hX
  have hk := lower hh (show k ∈ H by simp [hijk]) hX
  have hp : 0 < (minDeg F : ℝ) := by rw [he]; positivity
  have hp' : (minDeg F : ℝ) < ((insert (insert x A) (proj F i X)).card : ℝ) := by
    rw [card_insert_of_notMem hnew]; exact_mod_cast Nat.lt_succ_of_le hi
  have hpow : (2 : ℝ) ^ (3 * ((X.card : ℤ) - 2)) = (minDeg F : ℝ) ^ 3 := by
    rw [he, show 3 * ((X.card : ℤ) - 2) = ((Fintype.card α : ℤ) - 5) * (3 : ℕ) by omega,
      zpow_mul, zpow_natCast]
  rw [hpow, pow_succ, sq] at hb
  apply (not_lt_of_ge hb)
  exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg
    (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg hp' (by exact_mod_cast hj) hp (by positivity))
    (by exact_mod_cast hk) hp (by positivity)

private lemma balanced {a b c d m n t : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : m*n = 4*t) (hab : a+b ≤ m) (hcd : c+d ≤ n) (hac : t ≤ a*c) (hbd : t ≤ b*d) :
    2*a = m ∧ 2*c = n := by
  have aux (u v w : ℕ) (h : u+v ≤ w) : 4*u*v ≤ w^2 ∧ (4*u*v = w^2 → 2*u = w) := by
    have h1 := Nat.pow_le_pow_left h 2
    have h2 : 4*u*v ≤ (u+v)^2 := by zify; nlinarith [sq_nonneg ((u : ℤ)-v)]
    refine ⟨h2.trans h1,fun he => ?_⟩
    have he' : (u+v)^2 = w^2 := by omega
    have huv : u+v = w := by nlinarith
    zify at he huv ⊢
    nlinarith [sq_nonneg ((u : ℤ)-v)]
  obtain ⟨hab',fa⟩ := aux _ _ _ hab
  obtain ⟨hcd',fc⟩ := aux _ _ _ hcd
  have hprod : m^2*n^2 ≤ (4*a*b)*(4*c*d) := calc
    _ = 16*(t*t) := by rw [← mul_pow, he]; ring
    _ ≤ 16*((a*c)*(b*d)) := by gcongr
    _ = _ := by ring
  constructor
  · apply fa; apply le_antisymm hab'
    exact Nat.le_of_mul_le_mul_right (hprod.trans (Nat.mul_le_mul_left _ hcd')) (by positivity)
  · apply fc; apply le_antisymm hcd'
    exact Nat.le_of_mul_le_mul_left (hprod.trans (Nat.mul_le_mul_right _ hab')) (by positivity)

private lemma force {X : Finset α} (G K L : Finset (Finset α))
    (hg : ∀ A ∈ G, A ⊆ X) (hk : ∀ B ∈ K, B ⊆ X) (hl : ∀ C ∈ L, C ⊆ X)
    (ng : G.Nonempty) (nk : K.Nonempty) (nl : L.Nonempty)
    (eg : 2*G.card = 2^X.card) (ek : 2*K.card = 2^X.card) (el : 2*L.card = 2^X.card)
    (hc : ∀ A ∈ G, ∀ B ∈ K, ∀ C ∈ L, A ∪ B ∪ C ≠ X) :
    ∃ x ∈ X, ∀ A ∈ G ∪ K ∪ L, x ∉ A := by
  obtain ⟨C,hC⟩ := nl
  have cross : IsCrossUnionOn X G K := by
    intro A ha B hb e
    exact hc A ha B hb C hC (by rw [e,union_eq_left.mpr (hl C hC)])
  obtain ⟨U,hu,V,hv,he⟩ := (cross_union_bound X G K hg hk cross).2 ng nk (by omega)
  have hs := union_subset (hg _ hu) (hk _ hv)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (X \ (U ∪ V)).card = 1 by
    have := card_sdiff_add_card_eq_card hs; omega)
  have hxx := (mem_sdiff.mp (show x ∈ X \ (U ∪ V) by simp [hx])).1
  have hsub : L ⊆ (X.erase x).powerset := by
    intro A ha
    apply mem_powerset.mpr
    have hxa : x ∉ A := by
      intro h
      apply hc U hu V hv A ha
      exact Subset.antisymm (union_subset hs (hl _ ha)) (by
        intro y hy
        by_cases hd : y ∈ U ∪ V
        · exact mem_union_left _ hd
        have he : y ∈ X \ (U ∪ V) := mem_sdiff.mpr ⟨hy,hd⟩
        rw [hx,mem_singleton] at he
        exact mem_union_right _ (he.symm ▸ h))
    exact fun y hy => mem_erase.mpr ⟨by rintro rfl; contradiction,hl _ ha hy⟩
  have hall : X.erase x ∈ L := by
    have hcard := card_erase_add_one hxx
    have hle : (X.erase x).powerset.card ≤ L.card := by
      rw [card_powerset]; rw [← hcard, pow_succ] at el; omega
    rw [eq_of_subset_of_card_le hsub hle]
    exact mem_powerset_self _
  refine ⟨x,hxx,?_⟩
  intro A ha hxa
  rcases mem_union.mp ha with ha|ha
  · rcases mem_union.mp ha with ha|ha
    · exact hc A ha V hv _ hall (by have := hg _ ha; have := hk _ hv; ext; grind)
    · exact hc U hu A ha _ hall (by have := hg _ hu; have := hk _ ha; ext; grind)
  · exact notMem_erase _ _ (mem_powerset.mp (hsub ha) hxa)

private lemma part {X Y H : Finset α} (hcov : IsCovering F) (h4 : IsRUnion 4 F)
    (hh : IsHole F H) (h3 : H.card = 3) (hX : X ∈ F) (hY : Y ∈ F)
    (hall : H ∪ (X ∪ Y) = univ) (he : 2^X.card * 2^Y.card = 4 * minDeg F) :
    ∃ x ∈ X, ∀ A ∈ F, ∀ i ∈ H, i ∈ A → x ∉ A := by
  obtain ⟨i,j,k,_,_,_,heq⟩ := card_eq_three.mp h3
  have cross (W D : Finset α) (hd : D ∈ F) (hw : H ∪ (W ∪ D) = univ) :
      ∀ A ∈ proj F i W, ∀ B ∈ proj F j W, ∀ C ∈ proj F k W, A ∪ B ∪ C ≠ W := by
    intro A ha B hb C hc e
    obtain ⟨U,hu,hi,rfl⟩ := mem_proj.mp ha
    obtain ⟨V,hv,hj,rfl⟩ := mem_proj.mp hb
    obtain ⟨T,ht,hk,rfl⟩ := mem_proj.mp hc
    apply forbidden h4 hu hv ht hd
    ext y
    have hy : y ∈ H ∪ (W ∪ D) := by rw [hw]; simp
    have hy' := Finset.ext_iff.mp e y
    simp only [heq,mem_insert,mem_singleton,mem_union,mem_inter,mem_univ] at hy hy' ⊢
    grind only
  have pairs (W D : Finset α) (hd : D ∈ F) (hw : H ∪ (W ∪ D) = univ) :
      (proj F i W).card + (proj F j W).card ≤ 2^W.card ∧
      (proj F k W).card + (proj F j W).card ≤ 2^W.card := by
    obtain ⟨A,ha⟩ := pne hcov i W
    obtain ⟨C,hc⟩ := pne hcov k W
    constructor
    · refine (cross_union_bound W _ _ (fun _ h => sub h) (fun _ h => sub h) ?_).1
      intro U hu V hv e
      exact cross W D hd hw U hu V hv C hc (by rw [e,union_eq_left.mpr (sub hc)])
    · refine (cross_union_bound W _ _ (fun _ h => sub h) (fun _ h => sub h) ?_).1
      intro U hu V hv e
      exact cross W D hd hw A ha V hv U hu (by rw [union_assoc,union_comm V,e,union_eq_right.mpr (sub ha)])
  have bound (p : α) (hp : p ∈ H) : minDeg F ≤ (proj F p X).card * (proj F p Y).card := by
    rw [← card_product]
    apply (lower hh hp hall).trans
    apply card_le_card_of_injOn (fun S => (S ∩ X,S ∩ Y))
    · intro S hs
      obtain ⟨U,hu,hp,rfl⟩ := mem_proj.mp hs
      exact mem_product.mpr ⟨mem_proj.mpr ⟨U,hu,hp,by ext; simp⟩,
        mem_proj.mpr ⟨U,hu,hp,by ext; simp⟩⟩
    · intro S hs T ht e
      have es := inter_eq_left.mpr (sub hs)
      have et := inter_eq_left.mpr (sub ht)
      simp only [Prod.mk.injEq] at e
      rw [← es,← et,inter_union_distrib_left,inter_union_distrib_left,e.1,e.2]
  obtain ⟨hij,hkj⟩ := pairs X Y hY hall
  obtain ⟨hij',hkj'⟩ := pairs Y X hX (by rwa [union_comm Y X])
  have bi := bound i (by simp [heq])
  have bj := bound j (by simp [heq])
  have bk := bound k (by simp [heq])
  have ei := (balanced (by positivity) (by positivity) he hij hij' bi bj).1
  have ej := (balanced (by positivity) (by positivity) he (by rwa [add_comm]) (by rwa [add_comm]) bj bi).1
  have ek := (balanced (by positivity) (by positivity) he hkj hkj' bk bj).1
  obtain ⟨x,hx,h⟩ := force _ _ _ (fun _ h => sub h) (fun _ h => sub h) (fun _ h => sub h)
    (pne hcov i X) (pne hcov j X) (pne hcov k X) ei ej ek (cross X Y hY hall)
  refine ⟨x,hx,fun A ha p hp hpa hxa => h (A ∩ X) ?_ (mem_inter.mpr ⟨hxa,hx⟩)⟩
  simp only [heq, mem_insert, mem_singleton] at hp
  simp only [mem_union,mem_proj]
  rcases hp with rfl|rfl|rfl
  · exact Or.inl (Or.inl ⟨A,ha,hpa,rfl⟩)
  · exact Or.inl (Or.inr ⟨A,ha,hpa,rfl⟩)
  · exact Or.inr ⟨A,ha,hpa,rfl⟩

private lemma full {Z : Finset α} (h5 : Z.card = 5) (he : (minDeg F : ℝ) = 2 ^ ((Fintype.card α : ℤ) - 5)) :
    (univ \ Z).powerset.card = minDeg F := by
  have hc := card_sdiff_add_card_eq_card (subset_univ Z)
  rw [h5, card_univ] at hc
  rw [show (Fintype.card α : ℤ) - 5 = ((univ \ Z).card : ℤ) by omega, zpow_natCast] at he
  rw [card_powerset]
  exact_mod_cast he.symm

private lemma fill {Z : Finset α} (h5 : Z.card = 5) (he : (minDeg F : ℝ) = 2 ^ ((Fintype.card α : ℤ) - 5))
    (i : α) (havoid : ∀ A ∈ F, i ∈ A → ∀ j ∈ Z, j ∈ A → i = j) : insert i (univ \ Z) ∈ F := by
  let G := F.filter (fun A => i ∈ A)
  have hsub : G ⊆ (univ \ Z).powerset.image (insert i) := by
    intro A ha
    obtain ⟨ha,hi⟩ := mem_filter.mp ha
    exact mem_image.mpr ⟨A.erase i,mem_powerset.mpr (by
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => hne (havoid A ha hi j h hj).symm⟩),insert_erase hi⟩
  have hle : ((univ \ Z).powerset.image (insert i)).card ≤ G.card :=
    card_image_le.trans ((full h5 he).le.trans (ciInf_le' (deg F) i))
  have h : insert i (univ \ Z) ∈ G := by
    rw [eq_of_subset_of_card_le hsub hle]
    exact mem_image_of_mem _ (mem_powerset_self _)
  exact (mem_filter.mp h).1

private lemma rigid (hcov : IsCovering F) (h4 : IsRUnion 4 F) (hd : IsDownset F)
    (he : (minDeg F : ℝ) = 2 ^ ((Fintype.card α : ℤ) - 5))
    {A B : Finset α} (ha : A ∈ F) (hb : B ∈ F) (h3 : (A ∪ B).card + 3 = Fintype.card α) :
    ∃ Z : Finset α, Z.card = 5 ∧ F = braceDaykin Z := by
  let H := univ \ (A ∪ B)
  let Y := B \ A
  obtain ⟨hh,hc⟩ := (observation_2_4 F hcov h4).2 A ha B hb h3
  have hY : Y ∈ F := hd B hb _ sdiff_subset
  have hy : A ∪ Y = A ∪ B := by ext; simp only [Y,mem_union,mem_sdiff]; tauto
  have hall : H ∪ (A ∪ Y) = univ := by rw [hy]; simp [H]
  have hdis : Disjoint A Y := disjoint_sdiff_self_right
  have hcard := card_union_of_disjoint hdis
  rw [hy] at hcard
  have hp : 2^A.card * 2^Y.card = 4 * minDeg F := by
    have hr : (2:ℝ)^A.card * 2^Y.card = 4 * (minDeg F : ℝ) := by
      rw [← pow_add, he, ← zpow_natCast]
      rw [show ((A.card + Y.card : ℕ) : ℤ) = 2 + ((Fintype.card α : ℤ) - 5) by omega,
        zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      norm_num
    exact_mod_cast hr
  obtain ⟨x,hx,ax⟩ := part hcov h4 hh hc ha hY hall hp
  obtain ⟨y,hy',ay⟩ := part hcov h4 hh hc hY ha (by rwa [union_comm Y A]) (by rwa [mul_comm])
  have hxy : x ≠ y := fun e => disjoint_left.mp hdis hx (e.symm ▸ hy')
  have hxn : x ∉ H := by simp [H,hx]
  have hyn : y ∉ H := by simp [H,(mem_sdiff.mp hy').1]
  let Z := insert x (insert y H)
  have h5 : Z.card = 5 := by simp [Z,hxy,hxn,hyn,H,hc]
  have avoid (i : α) (hi : i ∈ H) : ∀ U ∈ F, i ∈ U → ∀ j ∈ Z, j ∈ U → i = j := by
    intro U hu hiu j hj hju
    rcases mem_insert.mp hj with rfl|hj
    · exact (ax _ hu i hi hiu hju).elim
    rcases mem_insert.mp hj with rfl|hj
    · exact (ay _ hu i hi hiu hju).elim
    exact card_le_one.mp (hh.2 U hu) _ (mem_inter.mpr ⟨hiu,hi⟩) _ (mem_inter.mpr ⟨hju,hj⟩)
  obtain ⟨i,j,k,_,_,_,hh3⟩ := card_eq_three.mp hc
  change H = _ at hh3
  have hi : i ∈ H := by simp [hh3]
  have hj : j ∈ H := by simp [hh3]
  have hk : k ∈ H := by simp [hh3]
  have hpair (U : Finset α) (hu : U ∈ F) (hxu : x ∈ U) (hyu : y ∈ U) : False := by
    apply forbidden h4 (fill h5 he i (avoid i hi)) (fill h5 he j (avoid j hj)) (fill h5 he k (avoid k hk)) hu
    ext v; simp only [Z,hh3,mem_insert,mem_sdiff,mem_union,mem_singleton,mem_univ]; grind
  have hole (U : Finset α) (hu : U ∈ F) : (U ∩ Z).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hpu,hp⟩ := mem_inter.mp hp
    obtain ⟨hqu,hq⟩ := mem_inter.mp hq
    by_cases ph : p ∈ H
    · exact avoid p ph U hu hpu q hq hqu
    by_cases qh : q ∈ H
    · exact (avoid q qh U hu hqu p hp hpu).symm
    simp only [Z,mem_insert] at hp hq
    grind
  refine ⟨Z,h5,Subset.antisymm (fun U hu => mem_filter.mpr ⟨mem_univ _,hole U hu⟩) ?_⟩
  intro U hu
  have hu' := card_le_one.mp (mem_filter.mp hu).2
  obtain ⟨p,hp,hpu⟩ : ∃ p ∈ Z, U ⊆ insert p (univ \ Z) := by
    by_cases h : (U ∩ Z).Nonempty
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,(mem_inter.mp hp).2,fun q hq => by
        by_cases hqz : q ∈ Z
        · exact mem_insert.mpr (.inl (hu' q (mem_inter.mpr ⟨hq,hqz⟩) p hp))
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ _,hqz⟩)⟩
    · exact ⟨x,mem_insert_self _ _,fun q hq => mem_insert_of_mem (mem_sdiff.mpr
        ⟨mem_univ _,fun hz => h ⟨q,mem_inter.mpr ⟨hq,hz⟩⟩⟩)⟩
  exact hd _ (fill h5 he p (fun V hv hpv q hq hqv => card_le_one.mp (hole V hv) _
    (mem_inter.mpr ⟨hpv,hp⟩) _ (mem_inter.mpr ⟨hqv,hq⟩))) _ hpu

end HoleRigidity
open HoleRigidity

theorem solution {α : Type*} [Fintype α] [DecidableEq α] (H21 : CitedThm21 α) (F : Finset (Finset α))
    (hcov : IsCovering F) (h4 : IsRUnion 4 F) (hd : IsDownset F) (H : Finset α)
    (hH : IsHole F H) (h3 : H.card = 3) :
    (minDeg F : ℝ) = (2 : ℝ) ^ ((Fintype.card α : ℤ) - 5) ↔
      ∃ Z : Finset α, Z.card = 5 ∧ F = braceDaykin Z := by
  constructor
  · intro he
    by_cases h : ∃ A ∈ F, ∃ B ∈ F, (A ∪ B).card + 3 = Fintype.card α
    · obtain ⟨A,ha,B,hb,h⟩ := h
      exact rigid hcov h4 hd he ha hb h
    push Not at h
    have ht := twoWitness H21 hcov h4 hH h3 he
    exact (ne_of_lt (prop_2_5 F hcov h4 hd ht (by
      intro A ha B hb
      have := (observation_2_4 F hcov h4).1 A ha B hb
      specialize h A ha B hb
      omega)) he).elim
  · rintro ⟨Z,hz,rfl⟩
    have hn := card_le_univ Z
    rw [(brace_daykin Z 4 hz).2.2, show (Fintype.card α : ℤ) - 5 = ((Fintype.card α - (4+1) : ℕ) : ℤ) by omega,
      zpow_natCast]
    norm_cast
