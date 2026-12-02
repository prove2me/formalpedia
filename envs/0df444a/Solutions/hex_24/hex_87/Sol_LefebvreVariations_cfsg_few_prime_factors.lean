-- Prove2me | solution 1 for LefebvreVariations.cfsg_few_prime_factors
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T19:25:21.814086+00:00
-- url     : https://prove2.me/submissions/9208abcd-7cd6-48c9-909e-15902f563422

import Mathlib

universe u

section CFSGHelpers

private lemma equiv_zmod_of_prime_card {G : Type u} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p) :
    Nonempty (G ≃* Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic G := isCyclic_of_prime_card hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  let f : Multiplicative (ZMod p) →* G :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        have hmod : (Multiplicative.toAdd (x * y)).val =
            ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % p := by
          rw [toAdd_mul]; exact ZMod.val_add _ _
        change g ^ (Multiplicative.toAdd (x * y)).val =
          g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
        calc g ^ (Multiplicative.toAdd (x * y)).val
            = g ^ (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % orderOf g) := by
                rw [hmod, hord]
          _ = g ^ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) := pow_mod_orderOf _ _
          _ = g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val := pow_add _ _ _ }
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hxlt : (Multiplicative.toAdd x).val < orderOf g := by rw [hord]; exact ZMod.val_lt _
    have hylt : (Multiplicative.toAdd y).val < orderOf g := by rw [hord]; exact ZMod.val_lt _
    have hmod : (Multiplicative.toAdd x).val % orderOf g = (Multiplicative.toAdd y).val % orderOf g :=
      pow_inj_mod.mp hxy
    rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective p hmod)
  have : Fintype G := Fintype.ofFinite G
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by
      rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩
  exact ⟨(MulEquiv.ofBijective f hfbij).symm⟩

private lemma not_simple_of_prime_pow {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hcard : Nat.card G = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p G := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center G := IsPGroup.bot_lt_center hP
  have htop : Subgroup.center G = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_left hbot_lt.ne'
  have : Fintype G := Fintype.ofFinite G
  have hdvd : p ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, hcard]; exact dvd_pow_self p (by omega)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hdvd
  let H : Subgroup G := Subgroup.zpowers g
  have hHnorm : H.Normal := by
    refine ⟨fun x hx y => ?_⟩
    have hy : y ∈ Subgroup.center G := htop ▸ Subgroup.mem_top y
    rw [Subgroup.mem_center_iff] at hy
    rw [← hy x, mul_inv_cancel_right]
    exact hx
  have hHcard : Nat.card H = p := by
    rw [Nat.card_zpowers, hg]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hHnorm with hbot | hHtop
  · have : Nat.card H = 1 := by rw [hbot]; exact Subgroup.card_bot
    have := hp.one_lt; omega
  · have : Nat.card H = Nat.card G := by rw [hHtop]; exact Subgroup.card_top
    rw [hHcard, hcard] at this
    have h2 : p ^ 1 < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [pow_one] at h2
    omega

private lemma not_simple_of_normalizer_le_centralizer {G : Type u} [Group G] [Finite G]
    [IsSimpleGroup G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hbot : (P : Subgroup G) ≠ ⊥) (htop : (P : Subgroup G) ≠ ⊤)
    (hle : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G)) : False := by
  let K := (MonoidHom.transferSylow P hle).ker
  have hcomp : K.IsComplement' (P : Subgroup G) :=
    MonoidHom.ker_transferSylow_isComplement' P hle
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K (MonoidHom.normal_ker _) with hK | hK
  · apply htop
    have hsup := hcomp.sup_eq_top
    rwa [hK, bot_sup_eq] at hsup
  · apply hbot
    have hdisj := hcomp.disjoint
    rwa [hK, top_disjoint] at hdisj

private lemma sylow_card_of_prime_pow_dvd {G : Type u} [Group G] [Finite G]
    {p k m : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ k * m) (hndvd : ¬ p ∣ m)
    (P : Sylow p G) : Nat.card P = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [P.card_eq_multiplicity, hcard]
  have hne0 : p ^ k * m ≠ 0 := by rw [← hcard]; exact Nat.card_pos.ne'
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hne0
  rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

private lemma not_simple_of_minFac_sq_not_dvd {G : Type u} [Group G] [Finite G]
    [IsSimpleGroup G] (hnsq : ¬ (Nat.card G).minFac ^ 2 ∣ Nat.card G)
    (hne : Nat.card G ≠ (Nat.card G).minFac) : False := by
  have hgt1 : 1 < Nat.card G := Finite.one_lt_card
  set p := (Nat.card G).minFac with hp_def
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hdvd : p ∣ Nat.card G := Nat.minFac_dvd _
  obtain ⟨m, hm⟩ := hdvd
  have hndvd : ¬ p ∣ m := by
    intro hpm; apply hnsq; obtain ⟨t, rfl⟩ := hpm; exact ⟨t, by rw [hm]; ring⟩
  let P : Sylow p G := default
  have hPcard : Nat.card P = p := by
    have := sylow_card_of_prime_pow_dvd hp (by rw [pow_one]; exact hm) hndvd P
    simpa using this
  have hcyc : IsCyclic P := isCyclic_of_prime_card hPcard
  have hle : Subgroup.normalizer (P : Set G) ≤ Subgroup.centralizer (P : Set G) :=
    IsCyclic.normalizer_le_centralizer hp_def.symm hcyc
  have hbot : (P : Subgroup G) ≠ ⊥ := by
    intro h; have : Nat.card P = 1 := by rw [h]; exact Subgroup.card_bot
    have := hp.one_lt; omega
  have htop : (P : Subgroup G) ≠ ⊤ := by
    intro h; have : Nat.card P = Nat.card G := by rw [h]; exact Subgroup.card_top
    omega
  exact not_simple_of_normalizer_le_centralizer P hbot htop hle

private lemma toPermHom_injective_of_proper {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
  let φ := MulAction.toPermHom G (G ⧸ H)
  have hker : φ.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker (MonoidHom.normal_ker φ) with hbot | htop
    · exact hbot
    · exfalso; apply hH; rw [eq_top_iff]; intro g _
      have hg : φ g = 1 := by rw [← MonoidHom.mem_ker, htop]; trivial
      have h1 : (φ g) ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by rw [hg]; rfl
      change ((g * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) at h1
      rw [mul_one, QuotientGroup.eq] at h1
      simpa using h1
  exact (MonoidHom.ker_eq_bot_iff φ).mp hker

private lemma card_dvd_factorial_of_proper {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (H : Subgroup G) (hH : H ≠ ⊤) : Nat.card G ∣ H.index.factorial := by
  have hinj := toPermHom_injective_of_proper H hH
  have hdvd := Subgroup.card_dvd_of_injective (MulAction.toPermHom G (G ⧸ H)) hinj
  rwa [Nat.card_perm, ← Subgroup.index_eq_card] at hdvd

private lemma equiv_a5_of_index_five {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hcard : Nat.card G = 60) (H : Subgroup G) (hidx : H.index = 5) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hH : H ≠ ⊤ := by
    intro h; rw [h, Subgroup.index_top] at hidx; omega
  have hinj := toPermHom_injective_of_proper H hH
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hfc : Fintype.card (G ⧸ H) = 5 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  let e : G ⧸ H ≃ Fin 5 := Fintype.equivFinOfCardEq hfc
  let ψ : G →* Equiv.Perm (Fin 5) :=
    { toFun := fun g => e.permCongr (MulAction.toPermHom G (G ⧸ H) g)
      map_one' := by ext x; simp
      map_mul' := fun x y => by ext a; simp [Equiv.permCongr_apply, mul_smul] }
  have hψinj : Function.Injective ψ := fun x y hxy => hinj (e.permCongr.injective hxy)
  have hbij : Function.Bijective ψ.rangeRestrict :=
    ⟨fun a b hab => hψinj (congrArg Subtype.val hab), ψ.rangeRestrict_surjective⟩
  have hrcard : Nat.card ψ.range = 60 := by
    rw [← hcard]
    exact Nat.card_congr (Equiv.ofBijective ψ.rangeRestrict hbij).symm
  have hridx : ψ.range.index = 2 := by
    have hmul := Subgroup.card_mul_index ψ.range
    rw [hrcard, Nat.card_perm, Nat.card_fin] at hmul
    norm_num at hmul
    omega
  have hrange : ψ.range = alternatingGroup (Fin 5) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two hridx
  exact ⟨(MulEquiv.ofBijective ψ.rangeRestrict hbij).trans (MulEquiv.subgroupCongr hrange)⟩

private lemma sylow_gt_one_of_simple {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hbot : (P : Subgroup G) ≠ ⊥) (htop : (P : Subgroup G) ≠ ⊤) :
    1 < Nat.card (Sylow p G) := by
  have hpos : 0 < Nat.card (Sylow p G) := Nat.card_pos
  by_contra hle
  have h1 : Nat.card (Sylow p G) = 1 := by omega
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h1).1
  have hnorm : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) hnorm with hb | ht
  · exact hbot hb
  · exact htop ht

private lemma count_order_prime {G : Type u} [Group G] [Finite G]
    {q : ℕ} (hq : q.Prime) (hQcard : ∀ Q : Sylow q G, Nat.card Q = q) :
    Nat.card (Sylow q G) * (q - 1) ≤ Nat.card {g : G // orderOf g = q} := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (Sylow q G) := Fintype.ofFinite (Sylow q G)
  let f : (Σ Q : Sylow q G, {x : Q // x ≠ 1}) → {g : G // orderOf g = q} := fun ⟨Q, x⟩ =>
    ⟨x.1.1, by
      have hdvd : orderOf (x.1 : G) ∣ q := by
        have h1 := orderOf_dvd_natCard x.1
        rw [← Subgroup.orderOf_coe] at h1
        change orderOf (x.1 : G) ∣ Nat.card (Q : Subgroup G) at h1
        rwa [hQcard Q] at h1
      have hne1 : orderOf (x.1 : G) ≠ 1 := by
        intro h1; apply x.2; exact Subtype.ext (orderOf_eq_one_iff.mp h1)
      exact (Nat.dvd_prime hq).mp hdvd |>.resolve_left hne1⟩
  have hfinj : Function.Injective f := by
    rintro ⟨Q₁, x₁⟩ ⟨Q₂, x₂⟩ h
    have hval : (x₁.1 : G) = (x₂.1 : G) := congrArg Subtype.val h
    have hQ : Q₁ = Q₂ := by
      have h1 : Subgroup.zpowers (x₁.1 : G) ≤ Q₁ := Subgroup.zpowers_le.mpr x₁.1.2
      have h2 : Subgroup.zpowers (x₁.1 : G) ≤ Q₂ := Subgroup.zpowers_le.mpr (hval ▸ x₂.1.2)
      have hc : Nat.card (Subgroup.zpowers (x₁.1 : G)) = q := by
        rw [Nat.card_zpowers]; exact (f ⟨Q₁, x₁⟩).2
      have heq1 : Subgroup.zpowers (x₁.1 : G) = Q₁ :=
        Subgroup.eq_of_le_of_card_ge h1 (by rw [hc, hQcard Q₁])
      have heq2 : Subgroup.zpowers (x₁.1 : G) = Q₂ :=
        Subgroup.eq_of_le_of_card_ge h2 (by rw [hc, hQcard Q₂])
      exact Sylow.ext (heq1.symm.trans heq2)
    subst hQ
    congr 1
    exact Subtype.ext (Subtype.ext hval)
  have hle := Nat.card_le_card_of_injective f hfinj
  have hlhs : Nat.card (Σ Q : Sylow q G, {x : Q // x ≠ 1}) = Nat.card (Sylow q G) * (q - 1) := by
    rw [Nat.card_sigma]
    have hterm : ∀ Q : Sylow q G, Nat.card {x : Q // x ≠ 1} = q - 1 := by
      intro Q
      have : Fintype Q := Fintype.ofFinite Q
      have := Classical.decEq Q
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq (1 : Q),
        ← Nat.card_eq_fintype_card]
      change Nat.card (Q : Subgroup G) - 1 = q - 1
      rw [hQcard Q]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  omega

private lemma union_two_distinct_subgroups_card {G : Type u} [Group G] [Finite G]
    {P₁ P₂ : Subgroup G} {m : ℕ} (h1 : Nat.card P₁ = m) (h2 : Nat.card P₂ = m) (hne : P₁ ≠ P₂) :
    m + 1 ≤ Nat.card {g : G // g ∈ P₁ ∨ g ∈ P₂} := by
  have hex : ∃ y : G, y ∈ P₂ ∧ y ∉ P₁ := by
    by_contra hall; push Not at hall
    exact hne (Subgroup.eq_of_le_of_card_ge (fun x hx => hall x hx) (by rw [h1, h2])).symm
  obtain ⟨y, hy2, hy1⟩ := hex
  let f : P₁ ⊕ Unit → {g : G // g ∈ P₁ ∨ g ∈ P₂} := fun o =>
    match o with
    | Sum.inl x => ⟨x.1, Or.inl x.2⟩
    | Sum.inr () => ⟨y, Or.inr hy2⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl x =>
      cases b with
      | inl z =>
        dsimp [f] at hab
        exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : {g : G // g ∈ P₁ ∨ g ∈ P₂} → G) hab))
      | inr u =>
        dsimp [f] at hab
        have hxy : (x : G) = y := congrArg Subtype.val hab
        exact absurd (hxy ▸ x.2) hy1
    | inr u =>
      cases b with
      | inl x =>
        dsimp [f] at hab
        have hyx : y = (x : G) := congrArg Subtype.val hab
        exact absurd (hyx.symm ▸ x.2) hy1
      | inr v => rfl
  have hle := Nat.card_le_card_of_injective f hfinj
  rw [Nat.card_sum, h1, Nat.card_unique] at hle
  exact hle

private lemma card_p_sq_mul_q_contradiction {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hk : 2 ≤ k) (hk3 : k ≤ 3)
    (hcard : Nat.card G = p ^ k * q) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hndvd_q : ¬ q ∣ p ^ k := by
    intro h
    have := (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one
    omega
  have hQcard : ∀ Q : Sylow q G, Nat.card Q = q := fun Q => by
    have := sylow_card_of_prime_pow_dvd hq (k := 1) (m := p ^ k) (by rw [pow_one, mul_comm]; exact hcard) hndvd_q Q
    simpa using this
  let Q0 : Sylow q G := default
  have hQbot : (Q0 : Subgroup G) ≠ ⊥ := by
    intro h; have := hQcard Q0; rw [h, Subgroup.card_bot] at this; have := hq.one_lt; omega
  have hQtop : (Q0 : Subgroup G) ≠ ⊤ := by
    intro h; have := hQcard Q0; rw [h, Subgroup.card_top, hcard] at this
    have hp2 : 2 ≤ p ^ k := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
    nlinarith [hq.pos]
  have hnq_gt : 1 < Nat.card (Sylow q G) := sylow_gt_one_of_simple Q0 hQbot hQtop
  have hnq_mod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
  have hnq_dvd : Nat.card (Sylow q G) ∣ p ^ k := by
    have hd := Sylow.card_dvd_index Q0
    have hmul := Subgroup.card_mul_index (Q0 : Subgroup G)
    rw [hQcard Q0, hcard] at hmul
    have hidx : (Q0 : Subgroup G).index = p ^ k := mul_left_cancel₀ hq.ne_zero (by linarith)
    rwa [hidx] at hd
  obtain ⟨j, hjle, hnq_eq⟩ := (Nat.dvd_prime_pow hp).mp hnq_dvd
  have hjne0 : j ≠ 0 := by intro h0; rw [h0, pow_zero] at hnq_eq; omega
  have hjne1 : j ≠ 1 := by
    intro h1; rw [h1, pow_one] at hnq_eq
    have hmod : p % q = 1 % q := by rwa [Nat.ModEq, hnq_eq] at hnq_mod
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hq.one_lt] at hmod
    have := hp.two_le; omega
  have hPcard : ∀ P : Sylow p G, Nat.card P = p ^ k := fun P =>
    sylow_card_of_prime_pow_dvd hp hcard (fun h => by
      have := (Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one; omega) P
  let P0 : Sylow p G := default
  have hPbot : (P0 : Subgroup G) ≠ ⊥ := by
    intro h; have := hPcard P0; rw [h, Subgroup.card_bot] at this
    have : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega); omega
  have hPtop : (P0 : Subgroup G) ≠ ⊤ := by
    intro h; have := hPcard P0; rw [h, Subgroup.card_top, hcard] at this
    have : 0 < p ^ k := pow_pos hp.pos k
    have := hq.one_lt; nlinarith
  have hnp_gt : 1 < Nat.card (Sylow p G) := sylow_gt_one_of_simple P0 hPbot hPtop
  have hPtwo : ∃ P₁ P₂ : Sylow p G, P₁ ≠ P₂ := by
    by_contra h; push Not at h
    have : Subsingleton (Sylow p G) := ⟨h⟩
    have : Nat.card (Sylow p G) = 1 := Nat.card_unique
    omega
  by_cases hjk : j = k
  · rw [hjk] at hnq_eq
    obtain ⟨P₁, P₂, hPne⟩ := hPtwo
    have hU := union_two_distinct_subgroups_card (hPcard P₁) (hPcard P₂) (fun h => hPne (Sylow.ext h))
    have hQ := count_order_prime hq hQcard
    rw [hnq_eq] at hQ
    let f : {g : G // g ∈ (P₁ : Subgroup G) ∨ g ∈ (P₂ : Subgroup G)} ⊕ {g : G // orderOf g = q} → G :=
      Sum.elim Subtype.val Subtype.val
    have hfinj : Function.Injective f := by
      rintro (x | x) (y | y) hab
      · exact congrArg Sum.inl (Subtype.ext hab)
      · exfalso
        have hord : orderOf x.1 ∣ p ^ k := by
          rcases x.2 with h1 | h2
          · have := orderOf_dvd_natCard (⟨x.1, h1⟩ : (P₁ : Subgroup G))
            rwa [← Subgroup.orderOf_coe, hPcard P₁] at this
          · have := orderOf_dvd_natCard (⟨x.1, h2⟩ : (P₂ : Subgroup G))
            rwa [← Subgroup.orderOf_coe, hPcard P₂] at this
        have hxy : x.1 = y.1 := hab
        rw [hxy, y.2] at hord
        exact hndvd_q hord
      · exfalso
        have hord : orderOf y.1 ∣ p ^ k := by
          rcases y.2 with h1 | h2
          · have := orderOf_dvd_natCard (⟨y.1, h1⟩ : (P₁ : Subgroup G))
            rwa [← Subgroup.orderOf_coe, hPcard P₁] at this
          · have := orderOf_dvd_natCard (⟨y.1, h2⟩ : (P₂ : Subgroup G))
            rwa [← Subgroup.orderOf_coe, hPcard P₂] at this
        have hxy : x.1 = y.1 := hab
        rw [← hxy, x.2] at hord
        exact hndvd_q hord
      · exact congrArg Sum.inr (Subtype.ext hab)
    have hle := Nat.card_le_card_of_injective f hfinj
    rw [Nat.card_sum, hcard] at hle
    have hq1 : 1 ≤ q := hq.one_le
    have hmul : p ^ k * (q - 1) + p ^ k = p ^ k * q := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hq.pos)
    omega
  · have hj2 : j = 2 := by omega
    have hk_eq : k = 3 := by omega
    rw [hj2] at hnq_eq
    have hqdvd : q ∣ (p - 1) * (p + 1) := by
      have hmod : p ^ 2 ≡ 1 [MOD q] := hnq_eq ▸ hnq_mod
      have hd := (Nat.modEq_iff_dvd' (one_le_pow₀ hp.one_le)).mp hmod.symm
      have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [hp.one_le, one_le_pow₀ hp.one_le]; ring
      rwa [hfac] at hd
    have hqp : p = 2 ∧ q = 3 := by
      rcases hq.dvd_mul.mp hqdvd with h1 | h2
      · have := Nat.le_of_dvd (by have := hp.two_le; omega) h1; omega
      · have := Nat.le_of_dvd (by omega) h2
        have hpeven : p = 2 := by
          by_contra hne2
          have := hp.two_le
          have hpodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hne2
          have hqeven : 2 ∣ q := ⟨(p + 1) / 2, by omega⟩
          have := (Nat.dvd_prime hq).mp hqeven |>.resolve_left (by decide)
          omega
        exact ⟨hpeven, by omega⟩
    rcases hqp with ⟨rfl, rfl⟩
    rw [hk_eq] at hcard; norm_num at hcard
    have hnp_dvd : Nat.card (Sylow 2 G) ∣ 3 := by
      have hd := Sylow.card_dvd_index P0
      have hmul := Subgroup.card_mul_index (P0 : Subgroup G)
      rw [hPcard P0, hk_eq, hcard] at hmul
      norm_num at hmul
      have hidx : (P0 : Subgroup G).index = 3 := by omega
      rwa [hidx] at hd
    have hnp3 : Nat.card (Sylow 2 G) = 3 := by
      have := (Nat.dvd_prime Nat.prime_three).mp hnp_dvd; omega
    have hNidx : (Subgroup.normalizer (P0 : Set G)).index = 3 := by
      rw [← Sylow.card_eq_index_normalizer P0, hnp3]
    have hNne : Subgroup.normalizer (P0 : Set G) ≠ ⊤ := by
      intro h; rw [h, Subgroup.index_top] at hNidx; omega
    have h24 := card_dvd_factorial_of_proper _ hNne
    rw [hcard, hNidx] at h24
    norm_num at h24

private lemma card_p_sq_q_sq_contradiction {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hcard : Nat.card G = p ^ 2 * q ^ 2) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hndvd_q : ¬ q ∣ p ^ 2 := by
    intro h
    have := (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one
    omega
  let Q0 : Sylow q G := default
  have hQcard : Nat.card Q0 = q ^ 2 :=
    sylow_card_of_prime_pow_dvd hq (k := 2) (m := p ^ 2) (by rw [mul_comm]; exact hcard) hndvd_q Q0
  have hQbot : (Q0 : Subgroup G) ≠ ⊥ := by
    intro h; rw [h, Subgroup.card_bot] at hQcard; have := hq.two_le; nlinarith
  have hQtop : (Q0 : Subgroup G) ≠ ⊤ := by
    intro h; rw [h, Subgroup.card_top, hcard] at hQcard
    have hp2 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
    have hq2 : 0 < q ^ 2 := pow_pos hq.pos 2
    nlinarith
  have hnq_gt : 1 < Nat.card (Sylow q G) := sylow_gt_one_of_simple Q0 hQbot hQtop
  have hnq_mod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
  have hnq_dvd : Nat.card (Sylow q G) ∣ p ^ 2 := by
    have hd := Sylow.card_dvd_index Q0
    have hmul := Subgroup.card_mul_index (Q0 : Subgroup G)
    rw [hQcard, hcard] at hmul
    have hidx : (Q0 : Subgroup G).index = p ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero) (by linarith)
    rwa [hidx] at hd
  obtain ⟨j, hjle, hnq_eq⟩ := (Nat.dvd_prime_pow hp).mp hnq_dvd
  have hj2 : j = 2 := by
    have h0 : j ≠ 0 := by intro h; rw [h, pow_zero] at hnq_eq; omega
    have h1 : j ≠ 1 := by
      intro h; rw [h, pow_one] at hnq_eq
      have hmod : p % q = 1 % q := by rwa [Nat.ModEq, hnq_eq] at hnq_mod
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hq.one_lt] at hmod
      have := hp.two_le; omega
    omega
  rw [hj2] at hnq_eq
  have hqdvd : q ∣ (p - 1) * (p + 1) := by
    have hmod : p ^ 2 ≡ 1 [MOD q] := hnq_eq ▸ hnq_mod
    have hd := (Nat.modEq_iff_dvd' (one_le_pow₀ hp.one_le)).mp hmod.symm
    have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [hp.one_le, one_le_pow₀ hp.one_le]; ring
    rwa [hfac] at hd
  have hqp : p = 2 ∧ q = 3 := by
    rcases hq.dvd_mul.mp hqdvd with h1 | h2
    · have := Nat.le_of_dvd (by have := hp.two_le; omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2
      have hpeven : p = 2 := by
        by_contra hne2
        have := hp.two_le
        have hpodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hne2
        have hqeven : 2 ∣ q := ⟨(p + 1) / 2, by omega⟩
        have := (Nat.dvd_prime hq).mp hqeven |>.resolve_left (by decide)
        omega
      exact ⟨hpeven, by omega⟩
  rcases hqp with ⟨rfl, rfl⟩
  norm_num at hcard hnq_eq
  have hNidx : (Subgroup.normalizer (Q0 : Set G)).index = 4 := by
    rw [← Sylow.card_eq_index_normalizer Q0, hnq_eq]
  have hNne : Subgroup.normalizer (Q0 : Set G) ≠ ⊤ := by
    intro h; rw [h, Subgroup.index_top] at hNidx; omega
  have h36 := card_dvd_factorial_of_proper _ hNne
  rw [hcard, hNidx] at h36
  norm_num at h36

private lemma card_p_sq_q_r_eq_60 {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hcard : Nat.card G = p ^ 2 * q * r) : Nat.card G = 60 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have hndvd_p : ¬ p ∣ q * r := by
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · have := (Nat.dvd_prime hq).mp h1 |>.resolve_left hp.ne_one; omega
    · have := (Nat.dvd_prime hr).mp h2 |>.resolve_left hp.ne_one; omega
  let P0 : Sylow p G := default
  have hPcard : Nat.card P0 = p ^ 2 :=
    sylow_card_of_prime_pow_dvd hp (k := 2) (m := q * r) (by rw [← mul_assoc]; exact hcard) hndvd_p P0
  have hPcomm : IsMulCommutative P0 := IsPGroup.isMulCommutative_of_card_eq_prime_sq hPcard
  have hPleC : (P0 : Subgroup G) ≤ Subgroup.centralizer (P0 : Set G) := fun x hx y hy =>
    (congrArg Subtype.val (hPcomm.1.1 ⟨x, hx⟩ ⟨y, hy⟩)).symm
  have hCleN : Subgroup.centralizer (P0 : Set G) ≤ Subgroup.normalizer (P0 : Set G) := fun x hx => by
    change x ∈ Subgroup.normalizer ((P0 : Subgroup G) : Set G)
    rw [Subgroup.mem_normalizer_iff]; intro y
    constructor
    · intro hy
      have hcomm : y * x = x * y := hx y hy
      rw [← hcomm, mul_inv_cancel_right]; exact hy
    · intro hy
      have hcomm : (x * y * x⁻¹) * x = x * (x * y * x⁻¹) := hx _ hy
      have h1 : x * y = x * (x * y * x⁻¹) := by rwa [inv_mul_cancel_right] at hcomm
      have heq : y = x * y * x⁻¹ := mul_left_cancel h1
      rwa [← heq] at hy
  have hPbot : (P0 : Subgroup G) ≠ ⊥ := by
    intro h; rw [h, Subgroup.card_bot] at hPcard; have := hp.two_le; nlinarith
  have hPtop : (P0 : Subgroup G) ≠ ⊤ := by
    intro h; rw [h, Subgroup.card_top, hcard] at hPcard
    have : 0 < p ^ 2 := pow_pos hp.pos 2
    have hqr : 4 ≤ q * r := by nlinarith [hq.two_le, hr.two_le]
    have hmul : p ^ 2 * q * r = p ^ 2 * (q * r) := by ring
    nlinarith
  have hnotle : ¬ Subgroup.normalizer (P0 : Set G) ≤ Subgroup.centralizer (P0 : Set G) :=
    fun hle => not_simple_of_normalizer_le_centralizer P0 hPbot hPtop hle
  set N := Subgroup.normalizer (P0 : Set G)
  set C := Subgroup.centralizer (P0 : Set G)
  have hCcard_dvd_N : Nat.card C ∣ Nat.card N := Subgroup.card_dvd_of_le hCleN
  have hPcard_dvd_C : p ^ 2 ∣ Nat.card C := hPcard ▸ Subgroup.card_dvd_of_le hPleC
  have hNcard_dvd_G : Nat.card N ∣ p ^ 2 * (q * r) := by
    have := Subgroup.card_subgroup_dvd_card N; rwa [hcard, mul_assoc] at this
  have hNC_gt1 : 1 < Nat.card N / Nat.card C := by
    have hCpos : 0 < Nat.card C := Nat.card_pos
    have hne : Nat.card C ≠ Nat.card N := fun heq => hnotle (Subgroup.eq_of_le_of_card_ge hCleN heq.ge).ge
    have hle : Nat.card C ≤ Nat.card N := Nat.le_of_dvd Nat.card_pos hCcard_dvd_N
    obtain ⟨m, hm⟩ := hCcard_dvd_N
    have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; omega
    have hm1' : m ≠ 1 := by intro h1; rw [h1, mul_one] at hm; exact hne hm.symm
    have hm1 : 1 < m := by omega
    rw [hm, Nat.mul_div_cancel_left m hCpos]; exact hm1
  set l := (Nat.card N / Nat.card C).minFac
  have hl : l.Prime := Nat.minFac_prime (by omega)
  have : Fact l.Prime := ⟨hl⟩
  have hldvd_q : l ∣ Nat.card N / Nat.card C := Nat.minFac_dvd _
  have hldvd_qr : l ∣ q * r := by
    obtain ⟨a, ha⟩ := hPcard_dvd_C; obtain ⟨b, hb⟩ := hCcard_dvd_N
    rw [hb, Nat.mul_div_cancel_left b Nat.card_pos] at hldvd_q
    have hdiv : p ^ 2 * (a * b) ∣ p ^ 2 * (q * r) := by rw [← mul_assoc, ← ha, ← hb]; exact hNcard_dvd_G
    exact hldvd_q.trans ((dvd_mul_left b a).trans ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp hdiv))
  have hl_eq : l = q ∨ l = r := by
    rcases hl.dvd_mul.mp hldvd_qr with h1 | h2
    · exact Or.inl ((Nat.dvd_prime hq).mp h1 |>.resolve_left hl.ne_one)
    · exact Or.inr ((Nat.dvd_prime hr).mp h2 |>.resolve_left hl.ne_one)
  have hpl : p < l := by rcases hl_eq with rfl | rfl <;> omega
  have hl_not_dvd_C : ¬ l ∣ Nat.card C := by
    intro hlC
    obtain ⟨a, ha⟩ := hPcard_dvd_C; obtain ⟨b, hb⟩ := hCcard_dvd_N
    rw [hb, Nat.mul_div_cancel_left b Nat.card_pos] at hldvd_q
    have hla : l ∣ a := by
      rw [ha] at hlC
      rcases hl.dvd_mul.mp hlC with h1 | h2
      · have := (Nat.dvd_prime hp).mp (hl.dvd_of_dvd_pow h1) |>.resolve_left hl.ne_one; omega
      · exact h2
    have hl2 : l ^ 2 ∣ a * b := by rw [sq]; exact mul_dvd_mul hla hldvd_q
    have hdiv : p ^ 2 * (a * b) ∣ p ^ 2 * (q * r) := by rw [← mul_assoc, ← ha, ← hb]; exact hNcard_dvd_G
    have hl2qr : l ^ 2 ∣ q * r := hl2.trans ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2)).mp hdiv)
    rcases hl_eq with rfl | rfl
    · have : l ∣ r := by rw [sq] at hl2qr; exact (Nat.mul_dvd_mul_iff_left hl.pos).mp hl2qr
      have := (Nat.dvd_prime hr).mp this |>.resolve_left hl.ne_one; omega
    · have : l ∣ q := by rw [sq, mul_comm q l] at hl2qr; exact (Nat.mul_dvd_mul_iff_left hl.pos).mp hl2qr
      have := (Nat.dvd_prime hq).mp this |>.resolve_left hl.ne_one; omega
  have : Fintype N := Fintype.ofFinite N
  have hldvd_N : l ∣ Fintype.card N := by
    rw [← Nat.card_eq_fintype_card]
    obtain ⟨b, hb⟩ := hCcard_dvd_N
    rw [hb, Nat.mul_div_cancel_left b Nat.card_pos] at hldvd_q
    rw [hb]; exact hldvd_q.trans (dvd_mul_left _ _)
  obtain ⟨x, hxord⟩ := exists_prime_orderOf_dvd_card l hldvd_N
  have hxnotC : (x : G) ∉ C := by
    intro hxC
    have hordG : orderOf (x : G) = l := (Subgroup.orderOf_coe x).trans hxord
    have hdvdC : orderOf (⟨(x : G), hxC⟩ : C) ∣ Nat.card C := orderOf_dvd_natCard _
    rw [← Subgroup.orderOf_coe (⟨(x : G), hxC⟩ : C), hordG] at hdvdC
    exact hl_not_dvd_C hdvdC
  let H : Subgroup N := Subgroup.zpowers x
  have hHcard : Nat.card H = l := by rw [Nat.card_zpowers, hxord]
  have hHP : IsPGroup l H := IsPGroup.of_card (by rw [pow_one]; exact hHcard)
  let act : MulAction H P0 :=
    { smul := fun h y =>
        ⟨h.1.1 * y.1 * h.1.1⁻¹,
          ((Subgroup.mem_normalizer_iff (H := (P0 : Subgroup G))).mp h.1.2 y.1).mp y.2⟩
      one_smul := fun y => Subtype.ext (by
        change ((1 : H).1.1 : G) * y.1 * ((1 : H).1.1 : G)⁻¹ = y.1
        simp only [OneMemClass.coe_one, inv_one, mul_one, one_mul])
      mul_smul := fun h₁ h₂ y => Subtype.ext (by
        change ((h₁ * h₂).1.1 : G) * y.1 * ((h₁ * h₂).1.1 : G)⁻¹ =
          (h₁.1.1 : G) * ((h₂.1.1 : G) * y.1 * (h₂.1.1 : G)⁻¹) * (h₁.1.1 : G)⁻¹
        simp only [Subgroup.coe_mul]; group) }
  have hmod := @IsPGroup.card_modEq_card_fixedPoints l H _ hHP _ (P0 : Subgroup G) act _
  let F : Subgroup P0 :=
    { carrier := @MulAction.fixedPoints H (P0 : Subgroup G) _ act
      mul_mem' := fun {a b} ha hb h => by
        apply Subtype.ext
        have ha' : (h.1.1 : G) * a.1 * h.1.1⁻¹ = a.1 := congrArg Subtype.val (ha h)
        have hb' : (h.1.1 : G) * b.1 * h.1.1⁻¹ = b.1 := congrArg Subtype.val (hb h)
        change (h.1.1 : G) * (a.1 * b.1) * h.1.1⁻¹ = a.1 * b.1
        calc (h.1.1 : G) * (a.1 * b.1) * h.1.1⁻¹
            = ((h.1.1 : G) * a.1 * h.1.1⁻¹) * ((h.1.1 : G) * b.1 * h.1.1⁻¹) := by group
          _ = a.1 * b.1 := by rw [ha', hb']
      one_mem' := fun h => Subtype.ext (by change (h.1.1 : G) * 1 * h.1.1⁻¹ = 1; group)
      inv_mem' := fun {a} ha h => by
        apply Subtype.ext
        have ha' : (h.1.1 : G) * a.1 * h.1.1⁻¹ = a.1 := congrArg Subtype.val (ha h)
        change (h.1.1 : G) * a.1⁻¹ * h.1.1⁻¹ = a.1⁻¹
        calc (h.1.1 : G) * a.1⁻¹ * h.1.1⁻¹ = ((h.1.1 : G) * a.1 * h.1.1⁻¹)⁻¹ := by group
          _ = a.1⁻¹ := by rw [ha'] }
  have hFcard_dvd : Nat.card F ∣ p ^ 2 := hPcard ▸ Subgroup.card_subgroup_dvd_card F
  obtain ⟨j, hjle, hFcard⟩ := (Nat.dvd_prime_pow hp).mp hFcard_dvd
  have hFne2 : j ≠ 2 := by
    intro hj2; rw [hj2] at hFcard
    have hFtop : F = ⊤ := Subgroup.eq_top_of_card_eq F (hFcard.trans hPcard.symm)
    apply hxnotC; intro y hy
    have hmemF : (⟨y, hy⟩ : (P0 : Subgroup G)) ∈ F := hFtop ▸ Subgroup.mem_top _
    have hfix : act.smul ⟨x, Subgroup.mem_zpowers x⟩ ⟨y, hy⟩ = ⟨y, hy⟩ :=
      hmemF ⟨x, Subgroup.mem_zpowers x⟩
    have hval : (x : G) * y * (x : G)⁻¹ = y := congrArg Subtype.val hfix
    calc y * (x : G) = ((x : G) * y * (x : G)⁻¹) * (x : G) := by rw [hval]
      _ = (x : G) * y := by group
  have hFcard_eq : Nat.card (@MulAction.fixedPoints H (P0 : Subgroup G) _ act) = p ^ j := hFcard
  rw [hPcard, hFcard_eq] at hmod
  have hjne1 : j ≠ 1 := by
    intro hj1; rw [hj1, pow_one] at hmod
    have hp2_ge : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_self p
    have hsub : l ∣ p ^ 2 - p := (Nat.modEq_iff_dvd' hp2_ge).mp hmod.symm
    have hfac : p ^ 2 - p = p * (p - 1) := by zify [hp.one_le, hp2_ge]; ring
    rw [hfac] at hsub
    rcases hl.dvd_mul.mp hsub with h1 | h2
    · have := (Nat.dvd_prime hp).mp h1 |>.resolve_left hl.ne_one; omega
    · have := Nat.le_of_dvd (by have := hp.two_le; omega) h2; omega
  have hj0 : j = 0 := by omega
  rw [hj0, pow_zero] at hmod
  have hldvd_sub : l ∣ (p - 1) * (p + 1) := by
    have hd := (Nat.modEq_iff_dvd' (one_le_pow₀ hp.one_le)).mp hmod.symm
    have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [hp.one_le, one_le_pow₀ hp.one_le]; ring
    rwa [hfac] at hd
  have hpl_eq : p = 2 ∧ l = 3 := by
    rcases hl.dvd_mul.mp hldvd_sub with h1 | h2
    · have := Nat.le_of_dvd (by have := hp.two_le; omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2
      have hpeven : p = 2 := by
        by_contra hne2
        have := hp.two_le
        have hpodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hne2
        have hleven : 2 ∣ l := ⟨(p + 1) / 2, by omega⟩
        have := (Nat.dvd_prime hl).mp hleven |>.resolve_left (by decide); omega
      exact ⟨hpeven, by omega⟩
  rcases hpl_eq with ⟨rfl, hl3⟩
  have hq3 : q = 3 := by rcases hl_eq with h1 | h2 <;> omega
  subst hq3
  have hr5 : 5 ≤ r := by
    by_contra hlt5; have : r = 4 := by omega
    subst this; exact absurd hr (by decide)
  have hndvd_r : ¬ r ∣ 12 := by
    intro h; have hr12 := Nat.le_of_dvd (by decide) h
    interval_cases r <;> first | exact absurd hr (by decide) | (exfalso; norm_num at h)
  have hRcard : ∀ R : Sylow r G, Nat.card R = r := fun R => by
    have := sylow_card_of_prime_pow_dvd hr (k := 1) (m := 12) (by rw [pow_one, mul_comm]; exact hcard) hndvd_r R
    simpa using this
  let R0 : Sylow r G := default
  have hRbot : (R0 : Subgroup G) ≠ ⊥ := fun h => by have := hRcard R0; rw [h, Subgroup.card_bot] at this; omega
  have hRtop : (R0 : Subgroup G) ≠ ⊤ := fun h => by have := hRcard R0; rw [h, Subgroup.card_top, hcard] at this; omega
  have hnr_gt : 1 < Nat.card (Sylow r G) := sylow_gt_one_of_simple R0 hRbot hRtop
  have hnr_mod : Nat.card (Sylow r G) ≡ 1 [MOD r] := card_sylow_modEq_one r G
  have hnr_dvd : Nat.card (Sylow r G) ∣ 12 := by
    have hd := Sylow.card_dvd_index R0
    have hmul := Subgroup.card_mul_index (R0 : Subgroup G)
    rw [hRcard R0, hcard] at hmul
    have hidx : (R0 : Subgroup G).index = 12 := mul_left_cancel₀ hr.ne_zero (by linarith)
    rwa [hidx] at hd
  have hnr_le : Nat.card (Sylow r G) ≤ 12 := Nat.le_of_dvd (by decide) hnr_dvd
  have hnr_ge : r + 1 ≤ Nat.card (Sylow r G) := by
    have hd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ Nat.card (Sylow r G))).mp hnr_mod.symm
    have := Nat.le_of_dvd (by omega) hd; omega
  have hnr_cases : Nat.card (Sylow r G) = 6 ∨ Nat.card (Sylow r G) = 12 := by
    set nr := Nat.card (Sylow r G)
    have hnr6 : 6 ≤ nr := by omega
    change nr ≤ 12 at hnr_le
    change nr ∣ 12 at hnr_dvd
    interval_cases nr <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; norm_num at hnr_dvd)
  rcases hnr_cases with hnr6 | hnr12
  · rw [hnr6] at hnr_mod
    have hr5' : r ∣ 5 := (Nat.modEq_iff_dvd' (by decide)).mp hnr_mod.symm
    have : r = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hr5' |>.resolve_left hr.ne_one
    rw [hcard, this]; norm_num
  · exfalso
    rw [hnr12] at hnr_mod
    have hr11 : r ∣ 11 := (Nat.modEq_iff_dvd' (by decide)).mp hnr_mod.symm
    have hr_eq : r = 11 := (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hr11 |>.resolve_left hr.ne_one
    subst hr_eq; norm_num at hcard
    have hQ3card : ∀ Q : Sylow 3 G, Nat.card Q = 3 := fun Q => by
      have := sylow_card_of_prime_pow_dvd Nat.prime_three (k := 1) (m := 44) (by rw [pow_one]; exact hcard) (by decide) Q
      simpa using this
    let Q3 : Sylow 3 G := default
    have hn3_gt : 1 < Nat.card (Sylow 3 G) := sylow_gt_one_of_simple Q3
      (fun h => by have := hQ3card Q3; rw [h, Subgroup.card_bot] at this; omega)
      (fun h => by have := hQ3card Q3; rw [h, Subgroup.card_top, hcard] at this; omega)
    have hn3_mod : Nat.card (Sylow 3 G) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 G
    have hn3_ge4 : 4 ≤ Nat.card (Sylow 3 G) := by
      have hd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ Nat.card (Sylow 3 G))).mp hn3_mod.symm
      have := Nat.le_of_dvd (by omega) hd; omega
    have hP2card : ∀ P : Sylow 2 G, Nat.card P = 4 := fun P =>
      sylow_card_of_prime_pow_dvd Nat.prime_two (k := 2) (m := 33) hcard (by decide) P
    have hnp2_gt : 1 < Nat.card (Sylow 2 G) := sylow_gt_one_of_simple P0 hPbot hPtop
    have hP2two : ∃ P₁ P₂ : Sylow 2 G, P₁ ≠ P₂ := by
      by_contra h; push Not at h
      have : Subsingleton (Sylow 2 G) := ⟨h⟩
      have : Nat.card (Sylow 2 G) = 1 := Nat.card_unique
      omega
    obtain ⟨P₁, P₂, hPne⟩ := hP2two
    have hU := union_two_distinct_subgroups_card (hP2card P₁) (hP2card P₂) (fun h => hPne (Sylow.ext h))
    have hc11 := count_order_prime (by decide : Nat.Prime 11) hRcard; rw [hnr12] at hc11
    have hc3 := count_order_prime Nat.prime_three hQ3card
    let S2 := {g : G // g ∈ (P₁ : Subgroup G) ∨ g ∈ (P₂ : Subgroup G)}
    let S3 := {g : G // orderOf g = 3}
    let S11 := {g : G // orderOf g = 11}
    let f : (S2 ⊕ S3) ⊕ S11 → G := Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
    have hord2 : ∀ x : S2, orderOf x.1 ∣ 4 := fun x => by
      rcases x.2 with h1 | h2
      · have := orderOf_dvd_natCard (⟨x.1, h1⟩ : (P₁ : Subgroup G)); rwa [← Subgroup.orderOf_coe, hP2card P₁] at this
      · have := orderOf_dvd_natCard (⟨x.1, h2⟩ : (P₂ : Subgroup G)); rwa [← Subgroup.orderOf_coe, hP2card P₂] at this
    have hfinj : Function.Injective f := by
      rintro ((a | a) | a) ((b | b) | b) hab <;> simp [f] at hab
      · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext hab)
      · exfalso; have h := hord2 a; rw [hab, b.2] at h; norm_num at h
      · exfalso; have h := hord2 a; rw [hab, b.2] at h; norm_num at h
      · exfalso; have h := hord2 b; rw [← hab, a.2] at h; norm_num at h
      · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext hab)
      · exfalso; have h1 := a.2; rw [hab, b.2] at h1; norm_num at h1
      · exfalso; have h := hord2 b; rw [← hab, a.2] at h; norm_num at h
      · exfalso; have h1 := a.2; rw [hab, b.2] at h1; norm_num at h1
      · exact congrArg Sum.inr (Subtype.ext hab)
    have hle := Nat.card_le_card_of_injective f hfinj
    rw [Nat.card_sum, Nat.card_sum, hcard] at hle
    dsimp only [S2, S3, S11] at hle
    omega

private lemma equiv_a5_of_card_60 {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hcard : Nat.card G = 60) : Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hP2card : ∀ P : Sylow 2 G, Nat.card P = 4 := fun P =>
    sylow_card_of_prime_pow_dvd Nat.prime_two (k := 2) (m := 15) hcard (by decide) P
  let P0 : Sylow 2 G := default
  have hPbot : (P0 : Subgroup G) ≠ ⊥ := by
    intro h; have := hP2card P0; rw [h, Subgroup.card_bot] at this; omega
  have hPtop : (P0 : Subgroup G) ≠ ⊤ := by
    intro h; have := hP2card P0; rw [h, Subgroup.card_top, hcard] at this; omega
  have hn2_gt : 1 < Nat.card (Sylow 2 G) := sylow_gt_one_of_simple P0 hPbot hPtop
  have hn2_dvd : Nat.card (Sylow 2 G) ∣ 15 := by
    have hd := Sylow.card_dvd_index P0
    have hmul := Subgroup.card_mul_index (P0 : Subgroup G)
    rw [hP2card P0, hcard] at hmul
    have hidx : (P0 : Subgroup G).index = 15 := by omega
    rwa [hidx] at hd
  have hn2_le : Nat.card (Sylow 2 G) ≤ 15 := Nat.le_of_dvd (by decide) hn2_dvd
  have hn2_cases : Nat.card (Sylow 2 G) = 3 ∨ Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
    set n2 := Nat.card (Sylow 2 G)
    change 1 < n2 at hn2_gt
    change n2 ≤ 15 at hn2_le
    change n2 ∣ 15 at hn2_dvd
    interval_cases n2 <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; norm_num at hn2_dvd)
  rcases hn2_cases with hn3 | hn5 | hn15
  · exfalso
    have hidx : (Subgroup.normalizer (P0 : Set G)).index = 3 := by
      rw [← Sylow.card_eq_index_normalizer P0, hn3]
    have hne : Subgroup.normalizer (P0 : Set G) ≠ ⊤ := by
      intro h; rw [h, Subgroup.index_top] at hidx; omega
    have h60 := card_dvd_factorial_of_proper _ hne
    rw [hcard, hidx] at h60; norm_num at h60
  · have hidx : (Subgroup.normalizer (P0 : Set G)).index = 5 := by
      rw [← Sylow.card_eq_index_normalizer P0, hn5]
    exact equiv_a5_of_index_five hcard _ hidx
  · by_cases hinter : ∃ P₁ P₂ : Sylow 2 G, P₁ ≠ P₂ ∧ (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) ≠ ⊥
    · obtain ⟨P₁, P₂, hne, hDne⟩ := hinter
      set D : Subgroup G := (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G)
      set ND : Subgroup G := Subgroup.normalizer (D : Set G)
      have hP1c : IsMulCommutative P₁ :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hP2card P₁]; norm_num)
      have hP2c : IsMulCommutative P₂ :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by rw [hP2card P₂]; norm_num)
      have hP1le : (P₁ : Subgroup G) ≤ ND := by
        intro g hg
        change g ∈ Subgroup.normalizer (D : Set G)
        rw [Subgroup.mem_normalizer_iff]
        intro d; constructor
        · intro hd
          have hcomm : g * d = d * g := congrArg Subtype.val (hP1c.1.1 ⟨g, hg⟩ ⟨d, hd.1⟩)
          rw [hcomm, mul_inv_cancel_right]; exact hd
        · intro hd
          have hcomm : g⁻¹ * (g * d * g⁻¹) = (g * d * g⁻¹) * g⁻¹ :=
            congrArg Subtype.val (hP1c.1.1 ⟨g⁻¹, P₁.1.inv_mem hg⟩ ⟨g * d * g⁻¹, hd.1⟩)
          have heq : g * d * g⁻¹ = d := by
            have h1 : g⁻¹ * (g * d * g⁻¹) * g = d := by group
            rw [hcomm] at h1; simpa [mul_assoc] using h1
          rwa [heq] at hd
      have hP2le : (P₂ : Subgroup G) ≤ ND := by
        intro g hg
        change g ∈ Subgroup.normalizer (D : Set G)
        rw [Subgroup.mem_normalizer_iff]
        intro d; constructor
        · intro hd
          have hcomm : g * d = d * g := congrArg Subtype.val (hP2c.1.1 ⟨g, hg⟩ ⟨d, hd.2⟩)
          rw [hcomm, mul_inv_cancel_right]; exact hd
        · intro hd
          have hcomm : g⁻¹ * (g * d * g⁻¹) = (g * d * g⁻¹) * g⁻¹ :=
            congrArg Subtype.val (hP2c.1.1 ⟨g⁻¹, P₂.1.inv_mem hg⟩ ⟨g * d * g⁻¹, hd.2⟩)
          have heq : g * d * g⁻¹ = d := by
            have h1 : g⁻¹ * (g * d * g⁻¹) * g = d := by group
            rw [hcomm] at h1; simpa [mul_assoc] using h1
          rwa [heq] at hd
      have h4dvd : 4 ∣ Nat.card ND :=
        hP2card P₁ ▸ Subgroup.card_dvd_of_le hP1le
      have hgt4 : 4 < Nat.card ND := by
        have hU := union_two_distinct_subgroups_card (hP2card P₁) (hP2card P₂) (fun h => hne (Sylow.ext h))
        let f : {g : G // g ∈ (P₁ : Subgroup G) ∨ g ∈ (P₂ : Subgroup G)} → ND :=
          fun x => ⟨x.1, x.2.elim (fun h => hP1le h) (fun h => hP2le h)⟩
        have hle := Nat.card_le_card_of_injective f (fun a b hab => Subtype.ext (congrArg (fun z : ND => (z : G)) hab))
        omega
      have hDneTop : D ≠ ⊤ := by
        intro htop
        have : Nat.card D = 60 := by rw [htop, Subgroup.card_top, hcard]
        have hdvd := Subgroup.card_dvd_of_le (inf_le_left : D ≤ (P₁ : Subgroup G))
        rw [this, hP2card P₁] at hdvd; norm_num at hdvd
      have hNDneTop : ND ≠ ⊤ := by
        intro htop
        have hnorm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hnorm with hb | ht
        · exact hDne hb
        · exact hDneTop ht
      have hidx_mul := Subgroup.card_mul_index ND
      rw [hcard] at hidx_mul
      have hidx_gt1 : 1 < ND.index := by
        by_contra hle
        have h1 : ND.index = 1 := by
          have := Subgroup.index_ne_zero_of_finite (H := ND); omega
        exact hNDneTop (Subgroup.index_eq_one.mp h1)
      obtain ⟨m, hm⟩ := h4dvd
      have hm1 : 1 < m := by omega
      have hidx_cases : ND.index = 3 ∨ ND.index = 5 := by
        rw [hm, mul_assoc] at hidx_mul
        have : m * ND.index = 15 := by omega
        have h15 : ND.index ∣ 15 := ⟨m, by linarith⟩
        have hle15 : ND.index ≤ 7 := by nlinarith
        set k := ND.index
        change 1 < k at hidx_gt1
        interval_cases k <;>
          first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; norm_num at h15)
      rcases hidx_cases with hidx3 | hidx5
      · exfalso
        have h60 := card_dvd_factorial_of_proper _ hNDneTop
        rw [hcard, hidx3] at h60; norm_num at h60
      · exact equiv_a5_of_index_five hcard _ hidx5
    · exfalso
      push Not at hinter
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hR5card : ∀ R : Sylow 5 G, Nat.card R = 5 := fun R => by
        have := sylow_card_of_prime_pow_dvd (by decide : Nat.Prime 5) (k := 1) (m := 12) (by rw [pow_one]; exact hcard) (by decide) R
        simpa using this
      let R5 : Sylow 5 G := default
      have hn5_gt : 1 < Nat.card (Sylow 5 G) := sylow_gt_one_of_simple R5
        (fun h => by have := hR5card R5; rw [h, Subgroup.card_bot] at this; omega)
        (fun h => by have := hR5card R5; rw [h, Subgroup.card_top, hcard] at this; omega)
      have hn5_mod : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 G
      have hn5_ge6 : 6 ≤ Nat.card (Sylow 5 G) := by
        have hd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ Nat.card (Sylow 5 G))).mp hn5_mod.symm
        have := Nat.le_of_dvd (by omega) hd; omega
      have hc5 := count_order_prime (by decide : Nat.Prime 5) hR5card
      have : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
      let f : (Σ P : Sylow 2 G, {x : P // x ≠ 1}) ⊕ {g : G // orderOf g = 5} → G :=
        Sum.elim (fun p => p.2.1.1) Subtype.val
      have hfinj : Function.Injective f := by
        rintro (⟨P₁, x₁⟩ | a) (⟨P₂, x₂⟩ | b) hab
        · dsimp [f] at hab
          have hP : P₁ = P₂ := by
            by_contra hne
            have hmem : (x₁.1 : G) ∈ (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) :=
              ⟨x₁.1.2, hab ▸ x₂.1.2⟩
            rw [hinter P₁ P₂ hne, Subgroup.mem_bot] at hmem
            exact x₁.2 (Subtype.ext hmem)
          subst hP
          exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hab))))
        · exfalso; dsimp [f] at hab
          have hord := orderOf_dvd_natCard x₁.1
          rw [← Subgroup.orderOf_coe] at hord
          change orderOf (x₁.1 : G) ∣ Nat.card (P₁ : Subgroup G) at hord
          rw [hP2card P₁, hab, b.2] at hord; norm_num at hord
        · exfalso; dsimp [f] at hab
          have hord := orderOf_dvd_natCard x₂.1
          rw [← Subgroup.orderOf_coe] at hord
          change orderOf (x₂.1 : G) ∣ Nat.card (P₂ : Subgroup G) at hord
          rw [hP2card P₂, ← hab, a.2] at hord; norm_num at hord
        · exact congrArg Sum.inr (Subtype.ext hab)
      have hle := Nat.card_le_card_of_injective f hfinj
      have hsig : Nat.card (Σ P : Sylow 2 G, {x : P // x ≠ 1}) = 45 := by
        rw [Nat.card_sigma]
        have hterm : ∀ P : Sylow 2 G, Nat.card {x : P // x ≠ 1} = 3 := fun P => by
          have : Fintype P := Fintype.ofFinite P
          have := Classical.decEq P
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq (1 : P),
            ← Nat.card_eq_fintype_card]
          change Nat.card (P : Subgroup G) - 1 = 3
          rw [hP2card P]
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, hn15]
      rw [Nat.card_sum, hsig, hcard] at hle
      omega

end CFSGHelpers

theorem solution (G : Type u) [Group G] [Finite G] [IsSimpleGroup G]
    (h : (Nat.primeFactorsList (Nat.card G)).length ≤ 4) :
    (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))) ∨
      Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hgt1 : 1 < Nat.card G := Finite.one_lt_card
  set L := Nat.primeFactorsList (Nat.card G) with hL_def
  have hprod : L.prod = Nat.card G := Nat.prod_primeFactorsList (by omega)
  have hmem : ∀ p ∈ L, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hsort : L.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted (Nat.card G)).pairwise
  have hminFac_eq : ∀ p t, L = p :: t → (Nat.card G).minFac = p := by
    intro p t hEq
    have hp : p.Prime := hmem p (by rw [hEq]; simp)
    have hpdvd : p ∣ Nat.card G := by
      rw [← hprod, hEq, List.prod_cons]; exact dvd_mul_right _ _
    have hle1 : (Nat.card G).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpdvd
    have hmf_prime : (Nat.card G).minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_mem : (Nat.card G).minFac ∈ L :=
      (Nat.mem_primeFactorsList (by omega)).mpr ⟨hmf_prime, Nat.minFac_dvd _⟩
    rw [hEq, List.mem_cons] at hmf_mem
    rcases hmf_mem with h1 | h2
    · exact h1
    · rw [hEq, List.pairwise_cons] at hsort
      have hle2 : p ≤ (Nat.card G).minFac := hsort.1 _ h2
      omega
  match hL : L with
  | [] =>
    rw [List.prod_nil] at hprod; omega
  | [p] =>
    have hp : p.Prime := hmem p (by simp)
    have hcard : Nat.card G = p := by rw [← hprod, List.prod_singleton]
    exact Or.inl ⟨p, hp, equiv_zmod_of_prime_card hp hcard⟩
  | [p, q] =>
    have hp : p.Prime := hmem p (by simp)
    have hq : q.Prime := hmem q (by simp)
    have hpq : p ≤ q := by simp at hsort; exact hsort
    have hcard : Nat.card G = p * q := by rw [← hprod]; simp
    by_cases heq : p = q
    · exfalso; subst heq; exact not_simple_of_prime_pow hp (le_refl 2) (by rw [hcard, sq])
    · exfalso
      have hmf := hminFac_eq p [q] rfl
      have hnsq : ¬ p ^ 2 ∣ Nat.card G := by
        rw [hcard, sq]; intro hd
        have : p ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
        have := (Nat.dvd_prime hq).mp this |>.resolve_left hp.ne_one; omega
      exact not_simple_of_minFac_sq_not_dvd (hmf ▸ hnsq)
        (by rw [hmf, hcard]; have := hp.pos; have := hq.one_lt; nlinarith)
  | [p, q, r] =>
    have hp : p.Prime := hmem p (by simp)
    have hq : q.Prime := hmem q (by simp)
    have hr : r.Prime := hmem r (by simp)
    have hle : p ≤ q ∧ q ≤ r := by simp at hsort; exact ⟨hsort.1.1, hsort.2⟩
    have hcard : Nat.card G = p * q * r := by rw [← hprod]; simp [mul_assoc]
    exfalso
    by_cases hpq : p < q
    · have hmf := hminFac_eq p [q, r] rfl
      have hnsq : ¬ p ^ 2 ∣ Nat.card G := by
        rw [hcard, sq, mul_assoc]; intro hd
        have h1 : p ∣ q * r := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
        rcases hp.dvd_mul.mp h1 with h2 | h3
        · have := (Nat.dvd_prime hq).mp h2 |>.resolve_left hp.ne_one; omega
        · have := (Nat.dvd_prime hr).mp h3 |>.resolve_left hp.ne_one; omega
      exact not_simple_of_minFac_sq_not_dvd (hmf ▸ hnsq)
        (by
          rw [hmf, hcard]
          have := hp.pos; have := hq.two_le; have := hr.two_le
          have : 2 ≤ q * r := by nlinarith
          have : p * q * r = p * (q * r) := by ring
          nlinarith)
    · have heq : p = q := by omega
      subst heq
      by_cases hpr : p = r
      · subst hpr; exact not_simple_of_prime_pow hp (by decide : 2 ≤ 3) (by rw [hcard]; ring)
      · exact card_p_sq_mul_q_contradiction hp hr (by omega) (le_refl 2) (by decide) (by rw [hcard]; ring)
  | [p, q, r, s] =>
    have hp : p.Prime := hmem p (by simp)
    have hq : q.Prime := hmem q (by simp)
    have hr : r.Prime := hmem r (by simp)
    have hs : s.Prime := hmem s (by simp)
    have hle : p ≤ q ∧ q ≤ r ∧ r ≤ s := by
      simp at hsort; exact ⟨hsort.1.1, hsort.2.1.1, hsort.2.2⟩
    have hcard : Nat.card G = p * q * r * s := by rw [← hprod]; simp [mul_assoc]
    by_cases hpq : p < q
    · exfalso
      have hmf := hminFac_eq p [q, r, s] rfl
      have hnsq : ¬ p ^ 2 ∣ Nat.card G := by
        rw [hcard, sq]; intro hd
        have h1 : p ∣ q * (r * s) := by
          have : p * p ∣ p * (q * (r * s)) := by convert hd using 1; ring
          exact (Nat.mul_dvd_mul_iff_left hp.pos).mp this
        rcases hp.dvd_mul.mp h1 with h2 | h3
        · have := (Nat.dvd_prime hq).mp h2 |>.resolve_left hp.ne_one; omega
        · rcases hp.dvd_mul.mp h3 with h4 | h5
          · have := (Nat.dvd_prime hr).mp h4 |>.resolve_left hp.ne_one; omega
          · have := (Nat.dvd_prime hs).mp h5 |>.resolve_left hp.ne_one; omega
      exact not_simple_of_minFac_sq_not_dvd (hmf ▸ hnsq)
        (by
          rw [hmf, hcard]
          have := hp.pos; have := hq.two_le; have := hr.two_le; have := hs.two_le
          have : 4 ≤ q * r := by nlinarith
          have : 2 ≤ q * r * s := by nlinarith
          have : p * q * r * s = p * (q * r * s) := by ring
          nlinarith)
    · have heq : p = q := by omega
      subst heq
      by_cases hpr : p = r
      · exfalso; subst hpr
        by_cases hps : p = s
        · subst hps; exact not_simple_of_prime_pow hp (by decide : 2 ≤ 4) (by rw [hcard]; ring)
        · exact card_p_sq_mul_q_contradiction hp hs (by omega) (by decide : 2 ≤ 3) (le_refl 3) (by rw [hcard]; ring)
      · by_cases hrs : r = s
        · exfalso; subst hrs; exact card_p_sq_q_sq_contradiction hp hr (by omega) (by rw [hcard]; ring)
        · exact Or.inr (equiv_a5_of_card_60 (card_p_sq_q_r_eq_60 hp hr hs (by omega) (by omega) (by rw [hcard]; ring)))
  | _ :: _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at h; omega
