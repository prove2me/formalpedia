-- Prove2me | solution 1 for LefebvreVariations.cfsg_order_lt_168
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T13:17:52.5401+00:00
-- url     : https://prove2.me/submissions/abde8bc8-919c-4e93-bb5a-ae8057466f97

import Mathlib

universe u

section CFSGLt168Helpers

private lemma not_prime_pow_card {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hnp : ¬ (Nat.card G).Prime) (p k : ℕ) (hp : p.Prime) : Nat.card G ≠ p ^ k := by
  intro hcard
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  have hcen_nt : Nontrivial ↥(Subgroup.center G) := hpg.center_nontrivial
  have hcen_ne_bot : Subgroup.center G ≠ ⊥ := (Subgroup.nontrivial_iff_ne_bot _).mp hcen_nt
  have hcen_norm : (Subgroup.center G).Normal := inferInstance
  have hcen_top : Subgroup.center G = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hcen_norm).resolve_left hcen_ne_bot
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hox_dvd : orderOf x ∣ p ^ k := hcard ▸ orderOf_dvd_natCard x
  have hox_ne_one : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx
  obtain ⟨m, _, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hox_dvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
    simp [hm0] at hm_eq
    exact hx hm_eq
  have hp_dvd : p ∣ orderOf x := by
    rw [hm_eq, show m = (m - 1) + 1 by omega, pow_succ]
    exact dvd_mul_left p _
  let g : G := x ^ (orderOf x / p)
  have hg_pow : g ^ p = 1 := by
    dsimp [g]
    rw [← pow_mul, Nat.div_mul_cancel hp_dvd, pow_orderOf_eq_one]
  have hg_ne : g ≠ 1 := by
    intro hg1
    have hdvd : orderOf x ∣ orderOf x / p := orderOf_dvd_iff_pow_eq_one.mpr hg1
    have hlt : orderOf x / p < orderOf x :=
      Nat.div_lt_self (Nat.pos_of_ne_zero (orderOf_pos x).ne') hp.one_lt
    exact absurd (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (orderOf_pos x) hp_dvd) hp.pos) hdvd)
      hlt.not_ge
  have hog : orderOf g = p :=
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hg_pow)).resolve_left
      (mt orderOf_eq_one_iff.mp hg_ne)
  let H : Subgroup G := Subgroup.zpowers g
  have hH_norm : H.Normal := ⟨fun n hn g' => by
    have hc : g' ∈ Subgroup.center G := hcen_top ▸ Subgroup.mem_top g'
    rw [← Subgroup.mem_center_iff.mp hc n, mul_inv_cancel_right]
    exact hn⟩
  have hH_card : Nat.card H = p := by rw [Nat.card_zpowers, hog]
  have hH_ne_bot : H ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hH_card
    exact hp.ne_one hH_card.symm
  have hH_top : H = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H hH_norm).resolve_left hH_ne_bot
  rw [hH_top, Subgroup.card_top] at hH_card
  exact hnp (hH_card ▸ hp)

private lemma embedding_into_alternatingGroup {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (h4 : 4 ≤ Nat.card G) {H : Subgroup G} [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] (hH : H ≠ ⊤) :
    ∃ φ : G →* alternatingGroup (G ⧸ H), Function.Injective φ := by
  let φ₀ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have hker_le : φ₀.ker ≤ H := fun g hg => by
    have hact : g • (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk (1 : G) := by
      have := congrArg (fun f : Equiv.Perm (G ⧸ H) => f (QuotientGroup.mk (1 : G)))
        (MonoidHom.mem_ker.mp hg)
      simpa [φ₀] using this
    have hmk : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (1 : G) := by
      simpa using hact
    have hinv : g⁻¹ * 1 ∈ H := QuotientGroup.eq.mp hmk
    simpa using H.inv_mem hinv
  have hker_ne_top : φ₀.ker ≠ ⊤ := fun htop => hH (top_le_iff.mp (htop ▸ hker_le))
  have hker_norm : φ₀.ker.Normal := inferInstance
  have hker_bot : φ₀.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hker_norm).resolve_right hker_ne_top
  have hφ₀_inj : Function.Injective φ₀ := (MonoidHom.ker_eq_bot_iff φ₀).mp hker_bot
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ₀
  have hψ_ne_bot : ψ.ker ≠ ⊥ := by
    intro hbot
    have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
    have hle : Nat.card G ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective ψ hψ_inj
    have hz : Nat.card ℤˣ = 2 := by simp
    omega
  have hψ_norm : ψ.ker.Normal := inferInstance
  have hψ_top : ψ.ker = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hψ_norm).resolve_left hψ_ne_bot
  have hmem : ∀ g : G, φ₀ g ∈ alternatingGroup (G ⧸ H) := fun g => by
    rw [Equiv.Perm.mem_alternatingGroup]
    have hg : g ∈ ψ.ker := hψ_top ▸ Subgroup.mem_top g
    exact MonoidHom.mem_ker.mp hg
  refine ⟨φ₀.codRestrict (alternatingGroup (G ⧸ H)) hmem, fun a b hab => ?_⟩
  exact hφ₀_inj (congrArg Subtype.val hab)

private lemma simple_proper_subgroup_bounds {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (h4 : 4 ≤ Nat.card G) {H : Subgroup G} (hH : H ≠ ⊤) :
    3 ≤ H.index ∧ (H.index < 8 → Nat.card G ∣ H.index.factorial / 2) := by
  classical
  have hne1 : H.index ≠ 1 := mt Subgroup.index_eq_one.mp hH
  have hne0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hne2 : H.index ≠ 2 := by
    intro h2
    have hnorm : H.Normal := Subgroup.normal_of_index_eq_two h2
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H hnorm with hbot | htop
    · have hmul := H.index_mul_card
      rw [h2, hbot, Subgroup.card_bot, mul_one] at hmul
      omega
    · exact hH htop
  refine ⟨by omega, fun _ => ?_⟩
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  obtain ⟨φ, hφ_inj⟩ := embedding_into_alternatingGroup h4 hH
  have hdvd : Nat.card φ.range ∣ Nat.card (alternatingGroup (G ⧸ H)) :=
    Subgroup.card_subgroup_dvd_card φ.range
  have hcard_range : Nat.card φ.range = Nat.card G :=
    Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm
  have : Nontrivial (G ⧸ H) := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, ← H.index_eq_card]
    omega
  have hcard_alt : Nat.card (alternatingGroup (G ⧸ H)) = H.index.factorial / 2 := by
    rw [nat_card_alternatingGroup, ← H.index_eq_card]
  rw [hcard_range, hcard_alt] at hdvd
  exact hdvd

private lemma iso_A5_of_index_five {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (h60 : Nat.card G = 60) {H : Subgroup G} (hidx : H.index = 5) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  have hH : H ≠ ⊤ := fun htop => by rw [htop, Subgroup.index_top] at hidx; omega
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  obtain ⟨φ, hφ_inj⟩ := embedding_into_alternatingGroup (by omega) hH
  let e_quot : (G ⧸ H) ≃ Fin 5 := Finite.equivFinOfCardEq (by rw [← H.index_eq_card, hidx])
  let e_perm : Equiv.Perm (G ⧸ H) ≃ Equiv.Perm (Fin 5) := Equiv.permCongr e_quot
  have hsign : ∀ σ : Equiv.Perm (G ⧸ H), Equiv.Perm.sign (e_perm σ) = Equiv.Perm.sign σ := fun σ => by
    symm
    exact Equiv.Perm.sign_eq_sign_of_equiv σ (e_perm σ) e_quot fun x => by
      simp [e_perm]
  let e_alt : alternatingGroup (G ⧸ H) ≃* alternatingGroup (Fin 5) :=
    { toFun := fun σ => ⟨e_perm σ.1, by
        rw [Equiv.Perm.mem_alternatingGroup, hsign, ← Equiv.Perm.mem_alternatingGroup]
        exact σ.2⟩
      invFun := fun τ => ⟨e_perm.symm τ.1, by
        rw [Equiv.Perm.mem_alternatingGroup, ← hsign (e_perm.symm τ.1),
          e_perm.apply_symm_apply, ← Equiv.Perm.mem_alternatingGroup]
        exact τ.2⟩
      left_inv := fun σ => Subtype.ext (e_perm.symm_apply_apply σ.1)
      right_inv := fun τ => Subtype.ext (e_perm.apply_symm_apply τ.1)
      map_mul' := fun σ₁ σ₂ => Subtype.ext (by ext x; simp [e_perm]) }
  let ψ : G →* alternatingGroup (Fin 5) := e_alt.toMonoidHom.comp φ
  have hψ_inj : Function.Injective ψ := e_alt.injective.comp hφ_inj
  let _ : Fintype G := Fintype.ofFinite G
  have hcard_eq : Fintype.card G = Fintype.card (alternatingGroup (Fin 5)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h60, nat_card_alternatingGroup,
      Nat.card_fin]
    decide
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard_eq⟩
  exact ⟨MulEquiv.ofBijective ψ hψ_bij⟩

private lemma sign_of_fixed_point_free_involution :
    ∀ (m : ℕ) (α : Type*) [Fintype α] [DecidableEq α],
      Fintype.card α = 2 * m → ∀ (σ : Equiv.Perm α), σ * σ = 1 → (∀ x, σ x ≠ x) →
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ m
  | 0, α, _, _, hcard, σ, _, _ => by
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa using hcard)
    have h1 : σ = 1 := Equiv.ext fun x => isEmptyElim x
    simp [h1]
  | m + 1, α, _, _, hcard, σ, hsq, hfix => by
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a⟩ := hne
    let b : α := σ a
    have hab : a ≠ b := (hfix a).symm
    have hσ_inv : ∀ x, σ (σ x) = x := fun x => congrArg (fun f : Equiv.Perm α => f x) hsq
    have hσb : σ b = a := hσ_inv a
    let τ : Equiv.Perm α := Equiv.swap a b * σ
    have hτa : τ a = a := by simp [τ, b, Equiv.swap_apply_right]
    have hτb : τ b = b := by simp [τ, hσb, Equiv.swap_apply_left]
    have hτ_other : ∀ x, x ≠ a → x ≠ b → τ x = σ x := fun x hxa hxb => by
      have hσx_a : σ x ≠ a := fun h => hxb (by rw [← hσ_inv x, h])
      have hσx_b : σ x ≠ b := fun h => hxa (by rw [← hσ_inv x, h, hσb])
      exact Equiv.swap_apply_of_ne_of_ne hσx_a hσx_b
    have hτ_sq : τ * τ = 1 := Equiv.ext fun x => by
      by_cases hxa : x = a
      · subst hxa; simp [hτa]
      · by_cases hxb : x = b
        · subst hxb; simp [hτb]
        · have hσx_a : σ x ≠ a := fun h => hxb (by rw [← hσ_inv x, h])
          have hσx_b : σ x ≠ b := fun h => hxa (by rw [← hσ_inv x, h, hσb])
          simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
          rw [hτ_other x hxa hxb, hτ_other (σ x) hσx_a hσx_b, hσ_inv x]
    let p : α → Prop := fun x => x ≠ a ∧ x ≠ b
    have hp_iff : ∀ x, p (τ x) ↔ p x := fun x => by
      by_cases hxa : x = a
      · subst hxa; simp [p, hτa]
      · by_cases hxb : x = b
        · subst hxb; simp [p, hτb]
        · have hσx_a : σ x ≠ a := fun h => hxb (by rw [← hσ_inv x, h])
          have hσx_b : σ x ≠ b := fun h => hxa (by rw [← hσ_inv x, h, hσb])
          simp [p, hxa, hxb, hτ_other x hxa hxb, hσx_a, hσx_b]
    have hp_fix : ∀ x, τ x ≠ x → p x := fun x htx =>
      ⟨fun hxa => htx (hxa ▸ hτa), fun hxb => htx (hxb ▸ hτb)⟩
    have hp_sub : ∀ y : {x : α // p x}, (τ.subtypePerm hp_iff) y ≠ y := fun y hy => by
      have hty : τ y.1 = y.1 := congrArg Subtype.val hy
      rw [hτ_other y.1 y.2.1 y.2.2] at hty
      exact hfix y.1 hty
    have hcard_not : Fintype.card {x : α // ¬p x} = 2 := by
      let e : {x : α // ¬p x} ≃ Bool :=
        { toFun := fun x => decide (x.1 = a)
          invFun := fun c => if c then ⟨a, by simp [p]⟩ else ⟨b, by simp [p]⟩
          left_inv := fun ⟨x, hx⟩ => by
            by_cases hxa : x = a
            · simp [hxa]
            · have hxb : x = b := by
                by_contra hxb
                exact hx ⟨hxa, hxb⟩
              simp [hxb, hab.symm]
          right_inv := fun c => by cases c <;> simp [hab.symm] }
      simpa using Fintype.card_congr e
    have hcard_p : Fintype.card {x : α // p x} = 2 * m := by
      have hsum := Fintype.card_subtype_compl p
      omega
    have ih := sign_of_fixed_point_free_involution m {x : α // p x} hcard_p (τ.subtypePerm hp_iff)
      (by
        ext ⟨y, hy⟩
        change τ (τ y) = y
        exact congrArg (fun f : Equiv.Perm α => f y) hτ_sq)
      hp_sub
    have hsign_τ : Equiv.Perm.sign τ = (-1 : ℤˣ) ^ m := by
      rw [← ih]
      exact (Equiv.Perm.sign_subtypePerm τ hp_iff hp_fix).symm
    have hsign_mul : Equiv.Perm.sign τ = Equiv.Perm.sign (Equiv.swap a b) * Equiv.Perm.sign σ :=
      Equiv.Perm.sign_mul _ _
    rw [hsign_τ, Equiv.Perm.sign_swap hab] at hsign_mul
    calc
      Equiv.Perm.sign σ = (-1 : ℤˣ) * ((-1 : ℤˣ) * Equiv.Perm.sign σ) := by
        rw [← mul_assoc]; simp
      _ = (-1 : ℤˣ) * (-1 : ℤˣ) ^ m := by rw [← hsign_mul]
      _ = (-1 : ℤˣ) ^ (m + 1) := by rw [pow_succ']

private lemma not_mod_four_eq_two {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (h4 : 4 ≤ Nat.card G) : Nat.card G % 4 ≠ 2 := by
  intro hmod
  classical
  let m : ℕ := Nat.card G / 2
  have hm_odd : m % 2 = 1 := by omega
  have hcard_eq : Nat.card G = 2 * m := by omega
  have h2dvd : 2 ^ 1 ∣ Nat.card G := ⟨m, by omega⟩
  have hv2 : (Nat.card G).factorization 2 = 1 := by
    have hndvd : ¬ 2 ^ 2 ∣ Nat.card G := by omega
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.card_pos).ne').mp h2dvd
    have h2 : ¬ 2 ≤ (Nat.card G).factorization 2 := fun hle =>
      hndvd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.card_pos).ne').mpr hle)
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
  have hP_card : Nat.card P = 2 := by rw [P.card_eq_multiplicity, hv2, pow_one]
  let _ : Fintype P := Fintype.ofFinite P
  have hP_one_lt : 1 < Fintype.card P := by rw [← Nat.card_eq_fintype_card, hP_card]; decide
  obtain ⟨g, hg_ne⟩ := Fintype.exists_ne_of_one_lt_card hP_one_lt (1 : P)
  have hg1 : (g : G) ≠ 1 := fun h => hg_ne (Subtype.ext h)
  have hg_sq : (g : G) * (g : G) = 1 := by
    have hdvd : orderOf (g : G) ∣ 2 := by
      have : orderOf g ∣ Nat.card P := orderOf_dvd_natCard g
      rw [hP_card] at this
      rwa [Subgroup.orderOf_coe]
    have h2 : orderOf (g : G) = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left (mt orderOf_eq_one_iff.mp hg1)
    have hp := pow_orderOf_eq_one (g : G)
    rw [h2, sq] at hp
    exact hp
  let _ : Fintype G := Fintype.ofFinite G
  let φ : G →* Equiv.Perm G := MulAction.toPermHom G G
  have hσ_sq : φ (g : G) * φ (g : G) = 1 := by rw [← map_mul, hg_sq, map_one]
  have hσ_fix : ∀ x : G, φ (g : G) x ≠ x := fun x hx => by
    change (g : G) * x = x at hx
    exact hg1 (by simpa using hx)
  have hsign := sign_of_fixed_point_free_involution m G
    (by rw [← Nat.card_eq_fintype_card, hcard_eq]) (φ (g : G)) hσ_sq hσ_fix
  have hm_pow : (-1 : ℤˣ) ^ m = -1 := by
    rw [show m = 2 * (m / 2) + 1 by omega, pow_add, pow_mul]
    simp
  rw [hm_pow] at hsign
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have hψ_ne_top : ψ.ker ≠ ⊤ := fun htop => by
    have hmem : (g : G) ∈ ψ.ker := htop ▸ Subgroup.mem_top _
    have h1 : ψ (g : G) = 1 := MonoidHom.mem_ker.mp hmem
    change Equiv.Perm.sign (φ (g : G)) = 1 at h1
    rw [hsign] at h1
    exact absurd h1 (by decide)
  have hψ_norm : ψ.ker.Normal := inferInstance
  have hψ_bot : ψ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hψ_norm).resolve_right hψ_ne_top
  have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hψ_bot
  have hle : Nat.card G ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective ψ hψ_inj
  have hz : Nat.card ℤˣ = 2 := by simp
  omega

private lemma sylow_normalizer_ne_top {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hnp : ¬ (Nat.card G).Prime) {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (P : Sylow p G) : Subgroup.normalizer (P : Set G) ≠ ⊤ := by
  have : Fact p.Prime := ⟨hp⟩
  intro htop
  have hnorm : (P : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp htop
  have hP_card : Nat.card P = p ^ (Nat.card G).factorization p := P.card_eq_multiplicity
  have hv : 0 < (Nat.card G).factorization p :=
    hp.factorization_pos_of_dvd (Nat.card_pos).ne' hdvd
  have hne_bot : (P : Subgroup G) ≠ ⊥ := fun hbot => by
    rw [hbot, Subgroup.card_bot] at hP_card
    have : 1 < p ^ (Nat.card G).factorization p := one_lt_pow₀ hp.one_lt hv.ne'
    omega
  have htopP : (P : Subgroup G) = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hnorm).resolve_left hne_bot
  rw [htopP, Subgroup.card_top] at hP_card
  exact not_prime_pow_card hnp p ((Nat.card G).factorization p) hp hP_card

private lemma sylow_bounds_for_prime {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hnp : ¬ (Nat.card G).Prime) (h4 : 4 ≤ Nat.card G)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G) :
    let n_p := Nat.card (Sylow p G)
    3 ≤ n_p ∧ n_p % p = 1 ∧ n_p ∣ (Nat.card G / p ^ (Nat.card G).factorization p) ∧
      (n_p < 8 → Nat.card G ∣ n_p.factorial / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have hnorm_ne_top : Subgroup.normalizer (P : Set G) ≠ ⊤ := sylow_normalizer_ne_top hnp hp hdvd P
  have hsub := simple_proper_subgroup_bounds h4 hnorm_ne_top
  rw [← P.card_eq_index_normalizer] at hsub
  have hmod : Nat.card (Sylow p G) % p = 1 := by
    have h1 := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h1
    exact h1
  have hdvd_m : Nat.card (Sylow p G) ∣ Nat.card G / p ^ (Nat.card G).factorization p := by
    have h1 : Nat.card (Sylow p G) ∣ P.index := Sylow.card_dvd_index P
    have hmul := P.index_mul_card
    rw [P.card_eq_multiplicity] at hmul
    have hidx : P.index = Nat.card G / p ^ (Nat.card G).factorization p :=
      (Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _) hmul.symm).symm
    rwa [← hidx]
  exact ⟨hsub.1, hmod, hdvd_m, hsub.2⟩

private lemma orderOf_dvd_card_sylow {G : Type u} [Group G] [Finite G]
    {p : ℕ} (P : Sylow p G) {x : G} (hx : x ∈ P.1) :
    orderOf x ∣ Nat.card P := by
  have h : orderOf (⟨x, hx⟩ : P.1) ∣ Nat.card P.1 := orderOf_dvd_natCard _
  rwa [← Subgroup.orderOf_coe (⟨x, hx⟩ : P.1)] at h

private lemma card_prime_order_elements_ge {G : Type u} [Group G] [Finite G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp : p.Prime) (hv : (Nat.card G).factorization p = 1) :
    Nat.card (Sylow p G) * (p - 1) ≤ (Finset.univ.filter fun x : G => orderOf x = p).card := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  let _ : Fintype (Sylow p G) := Fintype.ofFinite (Sylow p G)
  let S : Sylow p G → Finset G := fun P => Finset.univ.filter fun x : G => x ∈ P.1 ∧ x ≠ 1
  have hS_sub : ∀ P : Sylow p G, S P ⊆ Finset.univ.filter fun x : G => orderOf x = p := by
    intro P x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hP_card : Nat.card P = p := by rw [P.card_eq_multiplicity, hv, pow_one]
    have hdvd : orderOf x ∣ p := hP_card ▸ orderOf_dvd_card_sylow P hx.1
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (mt orderOf_eq_one_iff.mp hx.2)
  have hS_card : ∀ P : Sylow p G, (S P).card = p - 1 := fun P => by
    have hP_card : Nat.card P = p := by rw [P.card_eq_multiplicity, hv, pow_one]
    have h1 : (Finset.univ.filter fun x : G => x ∈ P.1).card = p := by
      have heq : (Finset.univ.filter fun x : G => x ∈ P.1).card = Fintype.card P := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rwa [← Nat.card_eq_fintype_card, hP_card] at heq
    have h_erase : S P = (Finset.univ.filter fun x : G => x ∈ P.1).erase 1 := by
      ext x; simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        and_comm]
    rw [h_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, P.1.one_mem⟩), h1]
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow p G)) S := by
    intro P _ Q _ hPQ
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxQ
    have hinf_dvd : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card P :=
      Subgroup.card_dvd_of_le (inf_le_left : P.1 ⊓ Q.1 ≤ P.1)
    have hP_card : Nat.card P = p := by rw [P.card_eq_multiplicity, hv, pow_one]
    rw [hP_card] at hinf_dvd
    have hx_inf : x ∈ P.1 ⊓ Q.1 := ⟨hxP.1, hxQ.1⟩
    have hinf_ne1 : Nat.card ↥(P.1 ⊓ Q.1) ≠ 1 := by
      intro h1
      have hbot : P.1 ⊓ Q.1 = ⊥ := Subgroup.card_eq_one.mp h1
      rw [hbot, Subgroup.mem_bot] at hx_inf
      exact hxP.2 hx_inf
    have hinf_eq_p : Nat.card ↥(P.1 ⊓ Q.1) = p := (hp.eq_one_or_self_of_dvd _ hinf_dvd).resolve_left hinf_ne1
    have hPQ_le : P.1 ≤ Q.1 := by
      have heq_inf : P.1 ⊓ Q.1 = P.1 :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hinf_eq_p, hP_card])
      exact heq_inf ▸ inf_le_right
    exact hPQ (Sylow.ext (P.3 Q.2 hPQ_le).symm)
  have hunion_sub : Finset.univ.biUnion S ⊆ Finset.univ.filter fun x : G => orderOf x = p :=
    Finset.biUnion_subset.mpr fun P _ => hS_sub P
  have hcard_union : (Finset.univ.biUnion S).card = Nat.card (Sylow p G) * (p - 1) := by
    rw [Finset.card_biUnion hS_disj]
    simp only [hS_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact hcard_union ▸ Finset.card_le_card hunion_sub

private lemma le_normalizer_of_comm {G : Type u} [Group G] {P I : Subgroup G}
    (hIP : I ≤ P) (hcomm : IsMulCommutative P) : P ≤ Subgroup.normalizer (I : Set G) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro n
  constructor
  · intro hn
    have hxn : x * n = n * x := congrArg Subtype.val (hcomm.1.1 ⟨x, hx⟩ ⟨n, hIP hn⟩)
    rw [hxn, mul_inv_cancel_right]
    exact hn
  · intro hn
    have hnP : n ∈ P := by
      have h1 := P.mul_mem (P.mul_mem (P.inv_mem hx) (hIP hn)) hx
      simpa [mul_assoc] using h1
    have hxn : x * n = n * x := congrArg Subtype.val (hcomm.1.1 ⟨x, hx⟩ ⟨n, hnP⟩)
    rwa [hxn, mul_inv_cancel_right] at hn

private lemma card_mul_le_of_le {G : Type u} [Group G] [Finite G]
    (P Q N : Subgroup G) (hPN : P ≤ N) (hQN : Q ≤ N) :
    Nat.card P * Nat.card Q ≤ Nat.card N * Nat.card ↥(P ⊓ Q) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let φ : P × Q → N := fun pq => ⟨pq.1.1 * pq.2.1, N.mul_mem (hPN pq.1.2) (hQN pq.2.2)⟩
  have hfib : ∀ y : N, (Finset.univ.filter fun pq : P × Q => φ pq = y).card ≤ Fintype.card ↥(P ⊓ Q) := by
    intro y
    let F := Finset.univ.filter fun pq : P × Q => φ pq = y
    by_cases hne : F.Nonempty
    · obtain ⟨⟨p₀, q₀⟩, hpq₀⟩ := hne
      have h0 : φ (p₀, q₀) = y := (Finset.mem_filter.mp hpq₀).2
      let ι : ↥F → ↥(P ⊓ Q) := fun ⟨⟨p, q⟩, hpq⟩ =>
        ⟨p₀.1⁻¹ * p.1, by
          have hpq' : φ (p, q) = y := (Finset.mem_filter.mp hpq).2
          have hmul : p.1 * q.1 = p₀.1 * q₀.1 := congrArg Subtype.val (hpq'.trans h0.symm)
          have heq_pq : p₀.1⁻¹ * p.1 = q₀.1 * q.1⁻¹ := by
            rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hmul, mul_inv_cancel_right]
          refine ⟨P.mul_mem (P.inv_mem p₀.2) p.2, ?_⟩
          rw [heq_pq]
          exact Q.mul_mem q₀.2 (Q.inv_mem q.2)⟩
      have hι_inj : Function.Injective ι := fun ⟨⟨p₁, q₁⟩, hpq₁⟩ ⟨⟨p₂, q₂⟩, hpq₂⟩ heq => by
        have h1 : φ (p₁, q₁) = y := (Finset.mem_filter.mp hpq₁).2
        have h2 : φ (p₂, q₂) = y := (Finset.mem_filter.mp hpq₂).2
        have hp12 : p₁ = p₂ := Subtype.ext (mul_left_cancel (congrArg Subtype.val heq))
        have hmul : p₁.1 * q₁.1 = p₂.1 * q₂.1 := congrArg Subtype.val (h1.trans h2.symm)
        rw [hp12] at hmul
        have hq12 : q₁ = q₂ := Subtype.ext (mul_left_cancel hmul)
        exact Subtype.ext (Prod.ext hp12 hq12)
      rw [← Fintype.card_coe (s := F)]
      exact Fintype.card_le_of_injective ι hι_inj
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [F, hne]
  have htot : Fintype.card (P × Q) = ∑ y : N, (Finset.univ.filter fun pq : P × Q => φ pq = y).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)]
    intro pq _; exact Finset.mem_univ _
  have hsum : ∑ y : N, (Finset.univ.filter fun pq : P × Q => φ pq = y).card ≤
      Fintype.card N * Fintype.card ↥(P ⊓ Q) := by
    calc
      ∑ y : N, (Finset.univ.filter fun pq : P × Q => φ pq = y).card
          ≤ ∑ _y : N, Fintype.card ↥(P ⊓ Q) := Finset.sum_le_sum fun y _ => hfib y
      _ = Fintype.card N * Fintype.card ↥(P ⊓ Q) := by simp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← Fintype.card_prod]
  exact htot ▸ hsum

private lemma factorization_eq_of_pow_dvd {n p k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : p ^ k ∣ n) (hnd : ¬ p ^ (k + 1) ∣ n) : n.factorization p = k := by
  have h1 := (hp.pow_dvd_iff_le_factorization hn.ne').mp hd
  have h2 : ¬ k + 1 ≤ n.factorization p := fun hle =>
    hnd ((hp.pow_dvd_iff_le_factorization hn.ne').mpr hle)
  omega

private def padicValAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n % p == 0 then 1 + padicValAux p fuel (n / p) else 0

private lemma padicValAux_eq {p : ℕ} (hp : p.Prime) :
    ∀ fuel n : ℕ, 0 < n → n < 2 ^ fuel → padicValAux p fuel n = n.factorization p
  | 0, _, hn, hlt => by omega
  | fuel + 1, n, hn, hlt => by
    by_cases hd : p ∣ n
    · have hmod : (n % p == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd)
      have hq_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      have hq_lt : n / p < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]
        calc
          n < 2 ^ (fuel + 1) := hlt
          _ = 2 ^ fuel * 2 := by rw [pow_succ]
          _ ≤ 2 ^ fuel * p := Nat.mul_le_mul_left _ hp.two_le
      have ih := padicValAux_eq hp fuel (n / p) hq_pos hq_lt
      have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hd).symm
      have hfac : n.factorization p = 1 + (n / p).factorization p := by
        conv_lhs => rw [hmul]
        rw [Nat.factorization_mul hp.ne_zero hq_pos.ne']
        simp [hp.factorization_self]
      simp [padicValAux, hmod, ih, hfac]
    · have hmod : (n % p == 0) = false := beq_false_of_ne (mt Nat.dvd_of_mod_eq_zero hd)
      have hfac : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
      simp [padicValAux, hmod, hfac]

private def halfFact : ℕ → ℕ
  | 3 => 3
  | 4 => 12
  | 5 => 60
  | 6 => 360
  | 7 => 2520
  | _ => 0

private lemma halfFact_eq {d : ℕ} (h3 : 3 ≤ d) (h8 : d < 8) : halfFact d = d.factorial / 2 := by
  interval_cases d <;> rfl

private def sylowCands (n p : ℕ) : List ℕ :=
  let v := padicValAux p 8 n
  let m := n / p ^ v
  (List.range (m + 1)).filter fun d =>
    3 ≤ d && d % p == 1 && m % d == 0 && (d ≥ 8 || halfFact d % n == 0)

private def minSylowCand (n p : ℕ) : ℕ :=
  (sylowCands n p).foldr min (n + 1)

private lemma list_foldr_min_le : ∀ (L : List ℕ) (B d : ℕ), d ∈ L → L.foldr min B ≤ d
  | [], _, _, hd => by cases hd
  | a :: t, B, d, hd => by
    simp only [List.foldr_cons, min_le_iff]
    rcases List.mem_cons.mp hd with rfl | ht
    · exact Or.inl le_rfl
    · exact Or.inr (list_foldr_min_le t B d ht)

private lemma list_sum_map_eq_finset_sum {f : ℕ → ℕ} :
    ∀ L : List ℕ, L.Nodup → (L.map f).sum = ∑ x ∈ L.toFinset, f x
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (List.mem_toFinset.not.mpr h.1), list_sum_map_eq_finset_sum t h.2]

private def allRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | k + 1, a => allRange f k a && allRange f k (a + 2 ^ k)

private lemma allRange_spec (f : ℕ → Bool) :
    ∀ k a n, allRange f k a = true → a ≤ n → n < a + 2 ^ k → f n = true
  | 0, a, n, h, h1, h2 => by
    have : n = a := by omega
    subst this
    exact h
  | k + 1, a, n, h, h1, h2 => by
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hlt : n < a + 2 ^ k
    · exact allRange_spec f k a n h.1 h1 hlt
    · have h2' : n < a + 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two] at h2; omega
      exact allRange_spec f k (a + 2 ^ k) n h.2 (by omega) h2'

private def primesLt168 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

private lemma primesLt168_nodup : primesLt168.Nodup := by decide

private lemma primesLt168_lt : ∀ p ∈ primesLt168, p < 168 := by decide

private def isPrimeLt168 (p : ℕ) : Bool :=
  2 ≤ p && [2, 3, 5, 7, 11].all fun d => p ≤ d || p % d != 0

private lemma isPrimeLt168_iff (p : ℕ) (hlt : p < 168) :
    isPrimeLt168 p = true ↔ p.Prime := by
  simp only [isPrimeLt168, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hdiv⟩
    by_contra hnp
    have hmf_pr : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hmf_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_le12 : p.minFac ≤ 12 := by nlinarith
    have hmf_lt : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega))
      (fun heq => hnp (heq ▸ hmf_pr))
    have hmf_mem : p.minFac ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
      have h2m : 2 ≤ p.minFac := hmf_pr.two_le
      interval_cases m : p.minFac
      · decide
      · decide
      · exact absurd hmf_pr (by decide)
      · decide
      · exact absurd hmf_pr (by decide)
      · decide
      · exact absurd hmf_pr (by decide)
      · exact absurd hmf_pr (by decide)
      · exact absurd hmf_pr (by decide)
      · decide
      · exact absurd hmf_pr (by decide)
    rcases hdiv p.minFac hmf_mem with hle | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hle : p ≤ d
    · exact Or.inl hle
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hd_ne1 : d ≠ 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | heq
      · exact hd_ne1 h1
      · omega

private lemma primesLt168_eq_isPrimeLt168 :
    allRange (fun p => !(p < 168) || (decide (p ∈ primesLt168) == isPrimeLt168 p)) 8 0 = true := by
  decide

private lemma mem_primesLt168 (p : ℕ) (hlt : p < 168) : p ∈ primesLt168 ↔ p.Prime := by
  have h := allRange_spec _ 8 0 p primesLt168_eq_isPrimeLt168 (Nat.zero_le p) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
  have heq : decide (p ∈ primesLt168) = isPrimeLt168 p := h.resolve_left (not_not.mpr hlt)
  rw [← isPrimeLt168_iff p hlt, ← heq, decide_eq_true_eq]

private def primeDivs (n : ℕ) : List ℕ :=
  primesLt168.filter fun p => n % p == 0

private def validSimpleOrder (n : ℕ) : Bool :=
  let ps := primeDivs n
  decide (4 ≤ n ∧ n < 168 ∧ n % 4 ≠ 2 ∧ !(n ∈ primesLt168) ∧ 2 ≤ ps.length) &&
  ps.all (fun p => !(sylowCands n p).isEmpty) &&
  (let p1 := ps.filter fun p => padicValAux p 8 n == 1
   let p1Sum := (p1.map fun p => minSylowCand n p * (p - 1)).sum
   let p2 := ps.filter fun p => 2 ≤ padicValAux p 8 n
   decide (p1Sum + 1 ≤ n) &&
   p2.all fun q => decide (p1Sum + (q ^ padicValAux q 8 n + 1) ≤ n))

private lemma validSimpleOrder_check :
    allRange (fun n => !(n < 168) || !validSimpleOrder n || n == 60 || n == 120 || n == 144) 8 0 = true := by
  decide

private lemma validSimpleOrder_eq (n : ℕ) (hlt : n < 168) (hv : validSimpleOrder n = true) :
    n = 60 ∨ n = 120 ∨ n = 144 := by
  have h := allRange_spec _ 8 0 n validSimpleOrder_check (Nat.zero_le n) (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq, hv,
    Bool.true_eq_false, or_false] at h
  rcases h with ((h1 | h60) | h120) | h144
  · exact absurd hlt h1
  · exact Or.inl h60
  · exact Or.inr (Or.inl h120)
  · exact Or.inr (Or.inr h144)

private lemma case_order_120 {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hnp : ¬ (Nat.card G).Prime) (h120 : Nat.card G = 120) : False := by
  have hb := sylow_bounds_for_prime hnp (by omega) (p := 5) Nat.prime_five (by rw [h120]; decide)
  dsimp only at hb
  have hv5 : (120 : ℕ).factorization 5 = 1 :=
    factorization_eq_of_pow_dvd Nat.prime_five (by decide) (by decide) (by decide)
  rw [h120, hv5] at hb
  have hm5 : 120 / 5 ^ 1 = 24 := by decide
  rw [hm5] at hb
  have hn5 : Nat.card (Sylow 5 G) = 6 := by
    have h3 : 3 ≤ Nat.card (Sylow 5 G) := hb.1
    have hmod : Nat.card (Sylow 5 G) % 5 = 1 := hb.2.1
    have hdvd : Nat.card (Sylow 5 G) ∣ 24 := hb.2.2.1
    have hle : Nat.card (Sylow 5 G) ≤ 24 := Nat.le_of_dvd (by decide) hdvd
    interval_cases k : Nat.card (Sylow 5 G) <;> simp_all
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
  let H := Subgroup.normalizer (P : Set G)
  have hH_idx : H.index = 6 := by rw [← P.card_eq_index_normalizer]; exact hn5
  have hH_ne_top : H ≠ ⊤ := sylow_normalizer_ne_top hnp Nat.prime_five (by rw [h120]; decide) P
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  obtain ⟨φ, hφ_inj⟩ := embedding_into_alternatingGroup (by omega) hH_ne_top
  let e_quot : (G ⧸ H) ≃ Fin 6 := Finite.equivFinOfCardEq (by rw [← H.index_eq_card, hH_idx])
  let e_perm : Equiv.Perm (G ⧸ H) ≃ Equiv.Perm (Fin 6) := Equiv.permCongr e_quot
  have hsign : ∀ σ : Equiv.Perm (G ⧸ H), Equiv.Perm.sign (e_perm σ) = Equiv.Perm.sign σ := fun σ => by
    symm
    exact Equiv.Perm.sign_eq_sign_of_equiv σ (e_perm σ) e_quot fun x => by
      simp [e_perm]
  let e_alt : alternatingGroup (G ⧸ H) ≃* alternatingGroup (Fin 6) :=
    { toFun := fun σ => ⟨e_perm σ.1, by
        rw [Equiv.Perm.mem_alternatingGroup, hsign, ← Equiv.Perm.mem_alternatingGroup]
        exact σ.2⟩
      invFun := fun τ => ⟨e_perm.symm τ.1, by
        rw [Equiv.Perm.mem_alternatingGroup, ← hsign (e_perm.symm τ.1),
          e_perm.apply_symm_apply, ← Equiv.Perm.mem_alternatingGroup]
        exact τ.2⟩
      left_inv := fun σ => Subtype.ext (e_perm.symm_apply_apply σ.1)
      right_inv := fun τ => Subtype.ext (e_perm.apply_symm_apply τ.1)
      map_mul' := fun σ₁ σ₂ => Subtype.ext (by ext x; simp [e_perm]) }
  let ψ : G →* alternatingGroup (Fin 6) := e_alt.toMonoidHom.comp φ
  have hψ_inj : Function.Injective ψ := e_alt.injective.comp hφ_inj
  let K : Subgroup (alternatingGroup (Fin 6)) := ψ.range
  have hK_card : Nat.card K = 120 := by
    rw [← h120]
    exact Nat.card_congr (Equiv.ofInjective ψ hψ_inj).symm
  have hA6_card : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hK_idx : K.index = 3 := by
    have hmul := K.index_mul_card
    rw [hK_card, hA6_card] at hmul
    omega
  have hK_ne_top : K ≠ ⊤ := fun htop => by rw [htop, Subgroup.index_top] at hK_idx; omega
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  have hA6_4 : 4 ≤ Nat.card (alternatingGroup (Fin 6)) := by omega
  have hb6 := simple_proper_subgroup_bounds hA6_4 hK_ne_top
  rw [hK_idx, hA6_card] at hb6
  have hdvd : 360 ∣ Nat.factorial 3 / 2 := hb6.2 (by decide)
  norm_num at hdvd

private lemma case_order_144 {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hnp : ¬ (Nat.card G).Prime) (h144 : Nat.card G = 144) : False := by
  classical
  have hb3 := sylow_bounds_for_prime hnp (by omega) (p := 3) Nat.prime_three (by rw [h144]; decide)
  have hv3 : (144 : ℕ).factorization 3 = 2 :=
    factorization_eq_of_pow_dvd Nat.prime_three (by decide) (by decide) (by decide)
  rw [h144, hv3] at hb3
  have hn3 : Nat.card (Sylow 3 G) = 16 := by
    have h3 : 3 ≤ Nat.card (Sylow 3 G) := hb3.1
    have hmod : Nat.card (Sylow 3 G) % 3 = 1 := hb3.2.1
    have hdvd : Nat.card (Sylow 3 G) ∣ 144 / 3 ^ 2 := hb3.2.2.1
    have hlt8 := hb3.2.2.2
    have hm : 144 / 3 ^ 2 = 16 := by decide
    rw [hm] at hdvd
    have hle : Nat.card (Sylow 3 G) ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    interval_cases k : Nat.card (Sylow 3 G) <;> simp_all
    norm_num at hlt8
  have hb2 := sylow_bounds_for_prime hnp (by omega) (p := 2) Nat.prime_two (by rw [h144]; decide)
  have hv2 : (144 : ℕ).factorization 2 = 4 :=
    factorization_eq_of_pow_dvd Nat.prime_two (by decide) (by decide) (by decide)
  rw [h144, hv2] at hb2
  have hn2 : Nat.card (Sylow 2 G) = 9 := by
    have h3 : 3 ≤ Nat.card (Sylow 2 G) := hb2.1
    have hdvd : Nat.card (Sylow 2 G) ∣ 144 / 2 ^ 4 := hb2.2.2.1
    have hlt8 := hb2.2.2.2
    have hm : 144 / 2 ^ 4 = 9 := by decide
    rw [hm] at hdvd
    have hle : Nat.card (Sylow 2 G) ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    interval_cases k : Nat.card (Sylow 2 G) <;> simp_all
    norm_num at hlt8
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hinter : ∃ P Q : Sylow 3 G, P ≠ Q ∧ P.1 ⊓ Q.1 ≠ ⊥
  · obtain ⟨P, Q, hPQ, hinf_ne⟩ := hinter
    let I : Subgroup G := P.1 ⊓ Q.1
    have hP_card : Nat.card P = 9 := by rw [P.card_eq_multiplicity, h144, hv3]; decide
    have hQ_card : Nat.card Q = 9 := by rw [Q.card_eq_multiplicity, h144, hv3]; decide
    have hI_dvd : Nat.card I ∣ 9 := hP_card ▸ Subgroup.card_dvd_of_le inf_le_left
    have hI_ne1 : Nat.card I ≠ 1 := fun h1 => hinf_ne (Subgroup.card_eq_one.mp h1)
    have hI_ne9 : Nat.card I ≠ 9 := fun h9 => by
      have heq_inf : I = P.1 := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h9, hP_card])
      have hPQ_le : P.1 ≤ Q.1 := heq_inf ▸ inf_le_right
      exact hPQ (Sylow.ext (P.3 Q.2 hPQ_le).symm)
    have hI_card : Nat.card I = 3 := by
      have hle : Nat.card I ≤ 9 := Nat.le_of_dvd (by decide) hI_dvd
      interval_cases k : Nat.card I <;> simp_all
    have hP_comm : IsMulCommutative P.1 :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP_card
    have hQ_comm : IsMulCommutative Q.1 :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hQ_card
    let N : Subgroup G := Subgroup.normalizer (I : Set G)
    have hPN : P.1 ≤ N := le_normalizer_of_comm inf_le_left hP_comm
    have hQN : Q.1 ≤ N := le_normalizer_of_comm inf_le_right hQ_comm
    have hle_mul := card_mul_le_of_le P.1 Q.1 N hPN hQN
    change Nat.card P * Nat.card Q ≤ Nat.card N * Nat.card I at hle_mul
    rw [hP_card, hQ_card, hI_card] at hle_mul
    have hN_ge : 27 ≤ Nat.card N := by omega
    have hN_dvd_idx := N.index_mul_card
    rw [h144] at hN_dvd_idx
    have h9_dvd : 9 ∣ Nat.card N := hP_card ▸ Subgroup.card_dvd_of_le hPN
    have hN_le : Nat.card N ≤ 144 := Nat.le_of_dvd (by decide)
      (h144 ▸ Subgroup.card_subgroup_dvd_card N)
    have hidx_cases : N.index = 1 ∨ N.index = 2 ∨ N.index = 4 := by
      have hidx_le : N.index ≤ 5 := by nlinarith
      interval_cases k : N.index <;> simp_all <;> omega
    rcases hidx_cases with h1 | h2 | h4
    · have hN_top : N = ⊤ := Subgroup.index_eq_one.mp h1
      have hI_norm : I.Normal := Subgroup.normalizer_eq_top_iff.mp hN_top
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal I hI_norm with hbot | htop
      · rw [hbot, Subgroup.card_bot] at hI_card; omega
      · rw [htop, Subgroup.card_top, h144] at hI_card; omega
    · have hN_ne_top : N ≠ ⊤ := fun ht => by rw [ht, Subgroup.index_top] at h2; omega
      have hb := simple_proper_subgroup_bounds (by omega) hN_ne_top
      omega
    · have hN_ne_top : N ≠ ⊤ := fun ht => by rw [ht, Subgroup.index_top] at h4; omega
      have hb := (simple_proper_subgroup_bounds (by omega) hN_ne_top).2 (by omega)
      rw [h4, h144] at hb
      norm_num at hb
  · push Not at hinter
    let _ : Fintype G := Fintype.ofFinite G
    let _ : Fintype (Sylow 3 G) := Fintype.ofFinite (Sylow 3 G)
    let S3 : Sylow 3 G → Finset G := fun P => Finset.univ.filter fun x : G => x ∈ P.1 ∧ x ≠ 1
    have hS3_card : ∀ P : Sylow 3 G, (S3 P).card = 8 := fun P => by
      have hP_card : Nat.card P = 9 := by rw [P.card_eq_multiplicity, h144, hv3]; decide
      have h1 : (Finset.univ.filter fun x : G => x ∈ P.1).card = 9 := by
        have heq : (Finset.univ.filter fun x : G => x ∈ P.1).card = Fintype.card P := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        rwa [← Nat.card_eq_fintype_card, hP_card] at heq
      have h_er : S3 P = (Finset.univ.filter fun x : G => x ∈ P.1).erase 1 := by
        ext x; simp [S3, ne_eq, and_comm]
      rw [h_er, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, P.1.one_mem⟩), h1]
    have hS3_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 3 G)) S3 := by
      intro P _ Q _ hPQ
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxQ
      have hbot := hinter P Q hPQ
      have hmem : x ∈ P.1 ⊓ Q.1 := ⟨hxP.1, hxQ.1⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hxP.2 hmem
    let U3 := Finset.univ.biUnion S3
    have hU3_card : U3.card = 128 := by
      rw [Finset.card_biUnion hS3_disj]
      simp [hS3_card, ← Nat.card_eq_fintype_card, hn3]
    have hU3_ord : ∀ x ∈ U3, orderOf x = 3 ∨ orderOf x = 9 := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨P, _, hxP⟩ := hx
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at hxP
      have hP_card : Nat.card P = 9 := by rw [P.card_eq_multiplicity, h144, hv3]; decide
      have hdvd : orderOf x ∣ 9 := hP_card ▸ orderOf_dvd_card_sylow P hxP.1
      have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hxP.2
      have hle : orderOf x ≤ 9 := Nat.le_of_dvd (by decide) hdvd
      interval_cases k : orderOf x <;> simp_all
    have h2_gt1 : 1 < Fintype.card (Sylow 2 G) := by
      rw [← Nat.card_eq_fintype_card, hn2]; decide
    obtain ⟨Q₁⟩ := Sylow.nonempty (p := 2) (G := G)
    obtain ⟨Q₂, hQ₂_ne⟩ := Fintype.exists_ne_of_one_lt_card h2_gt1 Q₁
    have hQ₂_sub : ¬ Q₂.1 ≤ Q₁.1 := fun hle => hQ₂_ne (Sylow.ext (Q₂.3 Q₁.2 hle)).symm
    obtain ⟨y, hy2, hy1⟩ : ∃ y : G, y ∈ Q₂.1 ∧ y ∉ Q₁.1 := Set.not_subset.mp hQ₂_sub
    let U2 := insert y (Finset.univ.filter fun x : G => x ∈ Q₁.1)
    have hQ₁_card : Nat.card Q₁ = 16 := by rw [Q₁.card_eq_multiplicity, h144, hv2]; decide
    have hQ₂_card : Nat.card Q₂ = 16 := by rw [Q₂.card_eq_multiplicity, h144, hv2]; decide
    have hU2_card : U2.card = 17 := by
      rw [Finset.card_insert_of_notMem (by simpa using hy1)]
      have h1 : (Finset.univ.filter fun x : G => x ∈ Q₁.1).card = 16 := by
        have heq : (Finset.univ.filter fun x : G => x ∈ Q₁.1).card = Fintype.card Q₁ := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        rwa [← Nat.card_eq_fintype_card, hQ₁_card] at heq
      omega
    have hdisj23 : Disjoint U3 U2 := by
      rw [Finset.disjoint_left]
      intro x hx3 hx2
      have hx_ord3 := hU3_ord x hx3
      have hx_dvd16 : orderOf x ∣ 16 := by
        simp only [U2, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
        rcases hx2 with hxy | hx1
        · rw [hxy]
          exact hQ₂_card ▸ orderOf_dvd_card_sylow Q₂ hy2
        · exact hQ₁_card ▸ orderOf_dvd_card_sylow Q₁ hx1
      rcases hx_ord3 with h | h <;> rw [h] at hx_dvd16 <;> norm_num at hx_dvd16
    have htot := Finset.card_le_univ (U3 ∪ U2)
    rw [Finset.card_union_of_disjoint hdisj23, hU3_card, hU2_card, ← Nat.card_eq_fintype_card, h144] at htot
    omega

private lemma case_order_60 {G : Type u} [Group G] [Finite G] [IsSimpleGroup G]
    (hnp : ¬ (Nat.card G).Prime) (h60 : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  have hb2 := sylow_bounds_for_prime hnp (by omega) (p := 2) Nat.prime_two (by rw [h60]; decide)
  have hv2 : (60 : ℕ).factorization 2 = 2 :=
    factorization_eq_of_pow_dvd Nat.prime_two (by decide) (by decide) (by decide)
  rw [h60, hv2] at hb2
  have hn2 : Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
    have h3 : 3 ≤ Nat.card (Sylow 2 G) := hb2.1
    have hdvd : Nat.card (Sylow 2 G) ∣ 60 / 2 ^ 2 := hb2.2.2.1
    have hlt8 := hb2.2.2.2
    have hm : 60 / 2 ^ 2 = 15 := by decide
    rw [hm] at hdvd
    have hle : Nat.card (Sylow 2 G) ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    interval_cases k : Nat.card (Sylow 2 G) <;> simp_all
    norm_num at hlt8
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hn2 with hn2_5 | hn2_15
  · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
    have hidx : (Subgroup.normalizer (P : Set G)).index = 5 := by
      rw [← P.card_eq_index_normalizer, hn2_5]
    exact iso_A5_of_index_five h60 hidx
  · by_cases hinter : ∃ P Q : Sylow 2 G, P ≠ Q ∧ P.1 ⊓ Q.1 ≠ ⊥
    · obtain ⟨P, Q, hPQ, hinf_ne⟩ := hinter
      let I : Subgroup G := P.1 ⊓ Q.1
      have hP_card : Nat.card P = 4 := by rw [P.card_eq_multiplicity, h60, hv2]; decide
      have hQ_card : Nat.card Q = 4 := by rw [Q.card_eq_multiplicity, h60, hv2]; decide
      have hI_dvd : Nat.card I ∣ 4 := hP_card ▸ Subgroup.card_dvd_of_le inf_le_left
      have hI_ne1 : Nat.card I ≠ 1 := fun h1 => hinf_ne (Subgroup.card_eq_one.mp h1)
      have hI_ne4 : Nat.card I ≠ 4 := fun h4 => by
        have heq_inf : I = P.1 := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [h4, hP_card])
        have hPQ_le : P.1 ≤ Q.1 := heq_inf ▸ inf_le_right
        exact hPQ (Sylow.ext (P.3 Q.2 hPQ_le).symm)
      have hI_card : Nat.card I = 2 := by
        have hle : Nat.card I ≤ 4 := Nat.le_of_dvd (by decide) hI_dvd
        interval_cases k : Nat.card I <;> simp_all
      have hP_comm : IsMulCommutative P.1 :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hP_card
      have hQ_comm : IsMulCommutative Q.1 :=
        IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hQ_card
      let N : Subgroup G := Subgroup.normalizer (I : Set G)
      have hPN : P.1 ≤ N := le_normalizer_of_comm inf_le_left hP_comm
      have hQN : Q.1 ≤ N := le_normalizer_of_comm inf_le_right hQ_comm
      have hle_mul := card_mul_le_of_le P.1 Q.1 N hPN hQN
      change Nat.card P * Nat.card Q ≤ Nat.card N * Nat.card I at hle_mul
      rw [hP_card, hQ_card, hI_card] at hle_mul
      have hN_ge : 8 ≤ Nat.card N := by omega
      have hN_dvd_idx := N.index_mul_card
      rw [h60] at hN_dvd_idx
      have h4_dvd : 4 ∣ Nat.card N := hP_card ▸ Subgroup.card_dvd_of_le hPN
      have hidx_cases : N.index = 1 ∨ N.index = 3 ∨ N.index = 5 := by
        have hidx_le : N.index ≤ 7 := by nlinarith
        interval_cases k : N.index <;> simp_all <;> omega
      rcases hidx_cases with h1 | h3 | h5
      · have hN_top : N = ⊤ := Subgroup.index_eq_one.mp h1
        have hI_norm : I.Normal := Subgroup.normalizer_eq_top_iff.mp hN_top
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal I hI_norm with hbot | htop
        · rw [hbot, Subgroup.card_bot] at hI_card; omega
        · rw [htop, Subgroup.card_top, h60] at hI_card; omega
      · exfalso
        have hN_ne_top : N ≠ ⊤ := fun ht => by rw [ht, Subgroup.index_top] at h3; omega
        have hb := (simple_proper_subgroup_bounds (by omega) hN_ne_top).2 (by omega)
        rw [h3, h60] at hb
        norm_num at hb
      · exact iso_A5_of_index_five h60 h5
    · exfalso
      push Not at hinter
      have hb5 := sylow_bounds_for_prime hnp (by omega) (p := 5) Nat.prime_five (by rw [h60]; decide)
      have hv5 : (60 : ℕ).factorization 5 = 1 :=
        factorization_eq_of_pow_dvd Nat.prime_five (by decide) (by decide) (by decide)
      rw [h60, hv5] at hb5
      have hn5 : Nat.card (Sylow 5 G) = 6 := by
        have h3 : 3 ≤ Nat.card (Sylow 5 G) := hb5.1
        have hmod : Nat.card (Sylow 5 G) % 5 = 1 := hb5.2.1
        have hdvd : Nat.card (Sylow 5 G) ∣ 60 / 5 ^ 1 := hb5.2.2.1
        have hm : 60 / 5 ^ 1 = 12 := by decide
        rw [hm] at hdvd
        have hle : Nat.card (Sylow 5 G) ≤ 12 := Nat.le_of_dvd (by decide) hdvd
        interval_cases k : Nat.card (Sylow 5 G) <;> simp_all
      let _ : Fintype G := Fintype.ofFinite G
      let _ : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
      have h5_cnt : 24 ≤ (Finset.univ.filter fun x : G => orderOf x = 5).card := by
        have := card_prime_order_elements_ge (G := G) Nat.prime_five (by rw [h60, hv5])
        rw [hn5] at this
        omega
      let S2 : Sylow 2 G → Finset G := fun P => Finset.univ.filter fun x : G => x ∈ P.1 ∧ x ≠ 1
      have hS2_card : ∀ P : Sylow 2 G, (S2 P).card = 3 := fun P => by
        have hP_card : Nat.card P = 4 := by rw [P.card_eq_multiplicity, h60, hv2]; decide
        have h1 : (Finset.univ.filter fun x : G => x ∈ P.1).card = 4 := by
          have heq : (Finset.univ.filter fun x : G => x ∈ P.1).card = Fintype.card P := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
                invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl }
          rwa [← Nat.card_eq_fintype_card, hP_card] at heq
        have h_er : S2 P = (Finset.univ.filter fun x : G => x ∈ P.1).erase 1 := by
          ext x; simp [S2, ne_eq, and_comm]
        rw [h_er, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, P.1.one_mem⟩), h1]
      have hS2_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 2 G)) S2 := by
        intro P _ Q _ hPQ
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxP hxQ
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxQ
        have hbot := hinter P Q hPQ
        have hmem : x ∈ P.1 ⊓ Q.1 := ⟨hxP.1, hxQ.1⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact hxP.2 hmem
      let U2 := Finset.univ.biUnion S2
      have hU2_card : U2.card = 45 := by
        rw [Finset.card_biUnion hS2_disj]
        simp [hS2_card, ← Nat.card_eq_fintype_card, hn2_15]
      have hdisj25 : Disjoint U2 (Finset.univ.filter fun x : G => orderOf x = 5) := by
        rw [Finset.disjoint_left]
        intro x hx2 hx5
        rw [Finset.mem_biUnion] at hx2
        obtain ⟨P, _, hxP⟩ := hx2
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hxP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx5
        have hP_card : Nat.card P = 4 := by rw [P.card_eq_multiplicity, h60, hv2]; decide
        have hdvd : orderOf x ∣ 4 := hP_card ▸ orderOf_dvd_card_sylow P hxP.1
        rw [hx5] at hdvd
        norm_num at hdvd
      have htot := Finset.card_le_univ (U2 ∪ Finset.univ.filter fun x : G => orderOf x = 5)
      rw [Finset.card_union_of_disjoint hdisj25, hU2_card, ← Nat.card_eq_fintype_card, h60] at htot
      omega

end CFSGLt168Helpers

theorem solution (G : Type u) [Group G] [Finite G] [IsSimpleGroup G]
    (hlt : Nat.card G < 168) :
    (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))) ∨
      Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  by_cases hp : (Nat.card G).Prime
  · have : Fact (Nat.card G).Prime := ⟨hp⟩
    have hcyc : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
    exact Or.inl ⟨Nat.card G, hp, ⟨(zmodCyclicMulEquiv hcyc).symm⟩⟩
  · have hpos : 0 < Nat.card G := Nat.card_pos
    have hne1 : Nat.card G ≠ 1 := by
      intro h1
      obtain ⟨x, hx⟩ := exists_ne (1 : G)
      obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp h1
      exact hx (hsub.elim x 1)
    have h4 : 4 ≤ Nat.card G := by
      by_contra hlt4
      have hle3 : Nat.card G ≤ 3 := by omega
      have hcases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
      rcases hcases with h1 | h2 | h3
      · exact hne1 h1
      · exact hp (h2 ▸ Nat.prime_two)
      · exact hp (h3 ▸ Nat.prime_three)
    have hnot42 : Nat.card G % 4 ≠ 2 := not_mod_four_eq_two h4
    let n := Nat.card G
    let ps := primeDivs n
    have hps_nodup : ps.Nodup := primesLt168_nodup.filter _
    have hps_mem : ∀ p, p ∈ ps ↔ p.Prime ∧ p ∣ n := fun p => by
      simp only [ps, primeDivs, List.mem_filter, beq_iff_eq]
      constructor
      · rintro ⟨hmem, hmod⟩
        exact ⟨(mem_primesLt168 p (primesLt168_lt p hmem)).mp hmem, Nat.dvd_of_mod_eq_zero hmod⟩
      · rintro ⟨hpr, hdvd⟩
        have hltp : p < 168 := lt_of_le_of_lt (Nat.le_of_dvd hpos hdvd) hlt
        exact ⟨(mem_primesLt168 p hltp).mpr hpr, Nat.mod_eq_zero_of_dvd hdvd⟩
    have hps_len : 2 ≤ ps.length := by
      by_contra hlt2
      have hle1 : ps.length ≤ 1 := by omega
      have hmin_mem : n.minFac ∈ ps :=
        (hps_mem n.minFac).mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩
      have hne0 : ps ≠ [] := List.ne_nil_of_mem hmin_mem
      obtain ⟨p, hemp⟩ : ∃ p, ps = [p] := by
        cases h : ps with
        | nil => exact absurd h hne0
        | cons p t =>
          simp only [h, List.length_cons] at hle1
          have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
          exact ⟨p, by simp [ht]⟩
      have hp_prime : p.Prime := ((hps_mem p).mp (hemp ▸ List.mem_singleton_self p)).1
      have h_all : ∀ q ∈ n.primeFactorsList, q = p := fun q hq => by
        have hq' : q ∈ ps :=
          (hps_mem q).mpr ⟨Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq⟩
        rw [hemp] at hq'
        exact List.mem_singleton.mp hq'
      have hn_pow : n = p ^ n.primeFactorsList.length := by
        have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hpos.ne'
        exact hprod.symm.trans (List.prod_eq_pow_card n.primeFactorsList p h_all)
      exact not_prime_pow_card hp p n.primeFactorsList.length hp_prime hn_pow
    have hcands : ∀ p ∈ ps, (!(sylowCands n p).isEmpty) = true := fun p hp_mem => by
      obtain ⟨hp_pr, hp_dvd⟩ := (hps_mem p).mp hp_mem
      have hvp : padicValAux p 8 n = n.factorization p := padicValAux_eq hp_pr 8 n hpos (by omega)
      have hb := sylow_bounds_for_prime hp h4 hp_pr hp_dvd
      have hmem : Nat.card (Sylow p G) ∈ sylowCands n p := by
        simp only [sylowCands, hvp, List.mem_filter, List.mem_range, Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        have hm_pos : 0 < n / p ^ n.factorization p :=
          Nat.div_pos (Nat.le_of_dvd hpos (Nat.ordProj_dvd n p)) (pow_pos hp_pr.pos _)
        have hle_m : Nat.card (Sylow p G) ≤ n / p ^ n.factorization p := Nat.le_of_dvd hm_pos hb.2.2.1
        refine ⟨by omega, ⟨⟨⟨hb.1, hb.2.1⟩, Nat.mod_eq_zero_of_dvd hb.2.2.1⟩, ?_⟩⟩
        by_cases h8 : Nat.card (Sylow p G) < 8
        · rw [halfFact_eq hb.1 h8]
          exact Or.inr (Nat.mod_eq_zero_of_dvd (hb.2.2.2 h8))
        · exact Or.inl (by omega)
      cases hsc : sylowCands n p with
      | nil => simp [hsc] at hmem
      | cons _ _ => rfl
    let _ : Fintype G := Fintype.ofFinite G
    let p1 := ps.filter fun p => padicValAux p 8 n == 1
    let p1Sum := (p1.map fun p => minSylowCand n p * (p - 1)).sum
    have hp1_nodup : p1.Nodup := hps_nodup.filter _
    let B : ℕ → Finset G := fun p => Finset.univ.filter fun x : G => orderOf x = p
    have hp1_le : ∀ p ∈ p1, minSylowCand n p * (p - 1) ≤ (B p).card := fun p hp_mem => by
      obtain ⟨hp_pr, hp_dvd⟩ := (hps_mem p).mp (List.mem_filter.mp hp_mem).1
      have hvp : padicValAux p 8 n = n.factorization p := padicValAux_eq hp_pr 8 n hpos (by omega)
      have hv1 : n.factorization p = 1 := by
        have := beq_iff_eq.mp (List.mem_filter.mp hp_mem).2
        rwa [← hvp]
      have hb := sylow_bounds_for_prime hp h4 hp_pr hp_dvd
      have hcand_mem : Nat.card (Sylow p G) ∈ sylowCands n p := by
        simp only [sylowCands, hvp, List.mem_filter, List.mem_range, Bool.and_eq_true,
          Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        have hm_pos : 0 < n / p ^ n.factorization p :=
          Nat.div_pos (Nat.le_of_dvd hpos (Nat.ordProj_dvd n p)) (pow_pos hp_pr.pos _)
        have hle_m : Nat.card (Sylow p G) ≤ n / p ^ n.factorization p := Nat.le_of_dvd hm_pos hb.2.2.1
        refine ⟨by omega, ⟨⟨⟨hb.1, hb.2.1⟩, Nat.mod_eq_zero_of_dvd hb.2.2.1⟩, ?_⟩⟩
        by_cases h8 : Nat.card (Sylow p G) < 8
        · rw [halfFact_eq hb.1 h8]
          exact Or.inr (Nat.mod_eq_zero_of_dvd (hb.2.2.2 h8))
        · exact Or.inl (by omega)
      have hmin_le : minSylowCand n p ≤ Nat.card (Sylow p G) :=
        list_foldr_min_le (sylowCands n p) (n + 1) _ hcand_mem
      have h1 := Nat.mul_le_mul_right (p - 1) hmin_le
      exact h1.trans (card_prime_order_elements_ge hp_pr hv1)
    have hB_disj : Set.PairwiseDisjoint (p1.toFinset : Set ℕ) B := fun p _ q _ hpq => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hxp hxq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hxp hxq
      exact hpq (hxp.symm.trans hxq)
    let U1 := p1.toFinset.biUnion B
    have hp1Sum_le_U1 : p1Sum ≤ U1.card := by
      calc
        p1Sum = ∑ p ∈ p1.toFinset, minSylowCand n p * (p - 1) :=
          list_sum_map_eq_finset_sum p1 hp1_nodup
        _ ≤ ∑ p ∈ p1.toFinset, (B p).card := Finset.sum_le_sum fun p hp_mem =>
          hp1_le p (List.mem_toFinset.mp hp_mem)
        _ = U1.card := (Finset.card_biUnion hB_disj).symm
    have hU1_ord : ∀ x ∈ U1, x ≠ 1 ∧ ∃ p ∈ p1, orderOf x = p := fun x hx => by
      rw [Finset.mem_biUnion] at hx
      obtain ⟨p, hp_mem, hxB⟩ := hx
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hxB
      have hp_pr : p.Prime := ((hps_mem p).mp (List.mem_filter.mp (List.mem_toFinset.mp hp_mem)).1).1
      exact ⟨fun h1 => by rw [h1, orderOf_one] at hxB; exact hp_pr.ne_one hxB.symm,
        p, List.mem_toFinset.mp hp_mem, hxB⟩
    have hp1Sum_one : p1Sum + 1 ≤ n := by
      have h1_not : (1 : G) ∉ U1 := fun h1 => (hU1_ord 1 h1).1 rfl
      have htot := Finset.card_le_univ (insert (1 : G) U1)
      rw [Finset.card_insert_of_notMem h1_not, ← Nat.card_eq_fintype_card] at htot
      omega
    let p2 := ps.filter fun p => 2 ≤ padicValAux p 8 n
    have hp2_bound : ∀ q ∈ p2, p1Sum + (q ^ padicValAux q 8 n + 1) ≤ n := fun q hq_mem => by
      obtain ⟨hq_pr, hq_dvd⟩ := (hps_mem q).mp (List.mem_filter.mp hq_mem).1
      have hvq : padicValAux q 8 n = n.factorization q := padicValAux_eq hq_pr 8 n hpos (by omega)
      have : Fact q.Prime := ⟨hq_pr⟩
      have hb_q := sylow_bounds_for_prime hp h4 hq_pr hq_dvd
      let _ : Fintype (Sylow q G) := Fintype.ofFinite (Sylow q G)
      have hq_gt1 : 1 < Fintype.card (Sylow q G) := by
        rw [← Nat.card_eq_fintype_card]; exact lt_of_lt_of_le (by decide) hb_q.1
      obtain ⟨Q₁⟩ := Sylow.nonempty (p := q) (G := G)
      obtain ⟨Q₂, hQ₂_ne⟩ := Fintype.exists_ne_of_one_lt_card hq_gt1 Q₁
      have hQ₂_sub : ¬ Q₂.1 ≤ Q₁.1 := fun hle => hQ₂_ne (Sylow.ext (Q₂.3 Q₁.2 hle)).symm
      obtain ⟨y, hy2, hy1⟩ : ∃ y : G, y ∈ Q₂.1 ∧ y ∉ Q₁.1 := Set.not_subset.mp hQ₂_sub
      let Uq := insert y (Finset.univ.filter fun x : G => x ∈ Q₁.1)
      have hQ₁_card : Nat.card Q₁ = q ^ n.factorization q := Q₁.card_eq_multiplicity
      have hQ₂_card : Nat.card Q₂ = q ^ n.factorization q := Q₂.card_eq_multiplicity
      have hUq_card : Uq.card = q ^ n.factorization q + 1 := by
        rw [Finset.card_insert_of_notMem (by simpa using hy1)]
        have h1 : (Finset.univ.filter fun x : G => x ∈ Q₁.1).card = q ^ n.factorization q := by
          have heq : (Finset.univ.filter fun x : G => x ∈ Q₁.1).card = Fintype.card Q₁ := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
                invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun ⟨_, _⟩ => rfl }
          rwa [← Nat.card_eq_fintype_card, hQ₁_card] at heq
        omega
      have hdisj_1q : Disjoint U1 Uq := by
        rw [Finset.disjoint_left]
        intro x hx1 hxq
        obtain ⟨_, p, hp_p1, hord_p⟩ := hU1_ord x hx1
        have hp_pr : p.Prime := ((hps_mem p).mp (List.mem_filter.mp hp_p1).1).1
        have hvp : padicValAux p 8 n = n.factorization p := padicValAux_eq hp_pr 8 n hpos (by omega)
        have hp_v1 : n.factorization p = 1 := by
          have := beq_iff_eq.mp (List.mem_filter.mp hp_p1).2
          rwa [← hvp]
        have hq_v2 : 2 ≤ n.factorization q := by
          have := decide_eq_true_eq.mp (List.mem_filter.mp hq_mem).2
          rwa [← hvq]
        have hne_pq : p ≠ q := fun heq => by rw [heq] at hp_v1; omega
        have hdvd_q : orderOf x ∣ q ^ n.factorization q := by
          simp only [Uq, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hxq
          rcases hxq with hxy | hx1q
          · rw [hxy]
            exact hQ₂_card ▸ orderOf_dvd_card_sylow Q₂ hy2
          · exact hQ₁_card ▸ orderOf_dvd_card_sylow Q₁ hx1q
        rw [hord_p] at hdvd_q
        have hdvd_pq : p ∣ q := Nat.Prime.dvd_of_dvd_pow hp_pr hdvd_q
        exact hne_pq ((hq_pr.eq_one_or_self_of_dvd p hdvd_pq).resolve_left hp_pr.ne_one)
      have htot := Finset.card_le_univ (U1 ∪ Uq)
      rw [Finset.card_union_of_disjoint hdisj_1q, hUq_card, ← Nat.card_eq_fintype_card] at htot
      rw [hvq]
      omega
    have hnot_mem : n ∉ primesLt168 := fun hm => hp ((mem_primesLt168 n hlt).mp hm)
    have hpart1 : decide (4 ≤ n ∧ n < 168 ∧ n % 4 ≠ 2 ∧ !(n ∈ primesLt168) ∧ 2 ≤ ps.length) = true := by
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨h4, hlt, hnot42, hnot_mem, hps_len⟩
    have hpart2 : ps.all (fun p => !(sylowCands n p).isEmpty) = true :=
      List.all_eq_true.mpr hcands
    have hpart3 : decide (p1Sum + 1 ≤ n) = true := decide_eq_true hp1Sum_one
    have hpart4 : p2.all (fun q => decide (p1Sum + (q ^ padicValAux q 8 n + 1) ≤ n)) = true :=
      List.all_eq_true.mpr fun q hq => decide_eq_true (hp2_bound q hq)
    have hvalid : validSimpleOrder n = true := by
      dsimp only [validSimpleOrder]
      change ((decide (4 ≤ n ∧ n < 168 ∧ n % 4 ≠ 2 ∧ !(n ∈ primesLt168) ∧ 2 ≤ ps.length) &&
        ps.all (fun p => !(sylowCands n p).isEmpty)) &&
        (decide (p1Sum + 1 ≤ n) &&
          p2.all (fun q => decide (p1Sum + (q ^ padicValAux q 8 n + 1) ≤ n)))) = true
      rw [hpart1, hpart2, hpart3, hpart4]
      rfl
    rcases validSimpleOrder_eq n hlt hvalid with h60 | h120 | h144
    · exact Or.inr (case_order_60 hp h60)
    · exact absurd (case_order_120 hp h120) False.elim
    · exact absurd (case_order_144 hp h144) False.elim
