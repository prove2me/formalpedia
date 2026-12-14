-- Prove2me | solution 1 for AsymSpecConn.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-14T00:43:48.344031+00:00
-- url     : https://prove2.me/submissions/3c9c758d-8564-4e76-b585-ccb6f8d2e255

import Mathlib

set_option autoImplicit false

open Module in
theorem w14_AsymSpecConn_lemma_3_6_core (F : Type*) [Field F] (G : Type*) [Group G] [Fintype G]
    (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V)
    (hρ : ρ.IsIrreducible) (W U : Submodule F V) :
    finrank F V * ∑ g : G, finrank F ↥(U ⊓ W.map (ρ g)) ≤
      finrank F U * (Fintype.card G * finrank F W) := by
  classical
  set f : Submodule F V → ℕ := fun X => ∑ g : G, finrank F ↥(X ⊓ W.map (ρ g)) with hfdef
  have hmul : ∀ g h : G, ∀ v : V, ρ g (ρ h v) = ρ (g * h) v := by
    intro g h v; rw [map_mul]; rfl
  let e : G → (V ≃ₗ[F] V) := fun h => LinearEquiv.ofLinearMap (ρ h) (ρ h⁻¹)
    (by ext v; simp [hmul]) (by ext v; simp [hmul])
  have he : ∀ h, ((e h : V ≃ₗ[F] V) : V →ₗ[F] V) = ρ h := fun h => rfl
  have hdim : ∀ (h : G) (X : Submodule F V), finrank F ↥(X.map (ρ h)) = finrank F X := by
    intro h X; rw [← he h]; exact LinearEquiv.finrank_map_eq (e h) X
  have hmapmap : ∀ (g h : G) (X : Submodule F V), (X.map (ρ h)).map (ρ g) = X.map (ρ (g * h)) := by
    intro g h X
    rw [← Submodule.map_comp, show (ρ g).comp (ρ h) = ρ (g * h) from by rw [map_mul]; rfl]
  have hinv : ∀ (h : G) (X : Submodule F V), f (X.map (ρ h)) = f X := by
    intro h X
    simp only [hfdef]
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    apply Finset.sum_congr rfl
    intro g _
    have : X.map (ρ h) ⊓ W.map (ρ ((Equiv.mulLeft h) g)) = (X ⊓ W.map (ρ g)).map (ρ h) := by
      rw [Submodule.map_inf _ (by rw [← he h]; exact (e h).injective), hmapmap]
      rfl
    rw [this, hdim]
  have hsup : ∀ X Y : Submodule F V, f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y) := by
    intro X Y
    simp only [hfdef]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro g _
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ W.map (ρ g)) (Y ⊓ W.map (ρ g))
    have h2 : (X ⊓ W.map (ρ g)) ⊓ (Y ⊓ W.map (ρ g)) = (X ⊓ Y) ⊓ W.map (ρ g) :=
      (inf_inf_distrib_right X Y _).symm
    have h3 : (X ⊓ W.map (ρ g)) ⊔ (Y ⊓ W.map (ρ g)) ≤ (X ⊔ Y) ⊓ W.map (ρ g) :=
      le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le inf_le_right inf_le_right)
    have h4 := Submodule.finrank_mono h3
    rw [h2] at h1
    omega
  have hbot : f ⊥ = 0 := by simp [hfdef]
  have htop : f ⊤ = Fintype.card G * finrank F W := by
    have h0 : ∀ g : G, finrank F ↥((⊤ : Submodule F V) ⊓ W.map (ρ g)) = finrank F W := fun g => by
      rw [top_inf_eq, hdim]
    show ∑ g : G, finrank F ↥((⊤ : Submodule F V) ⊓ W.map (ρ g)) = _
    rw [Finset.sum_congr rfl (fun g _ => h0 g)]
    simp
  have hfle : ∀ X, f X ≤ Fintype.card G * finrank F V := by
    intro X
    simp only [hfdef]
    calc _ ≤ ∑ _g : G, finrank F V := Finset.sum_le_sum (fun g _ => Submodule.finrank_le _)
      _ = _ := by simp
  by_cases hU : U = ⊥
  · subst hU; rw [show (∑ g : G, finrank F ↥((⊥ : Submodule F V) ⊓ W.map (ρ g))) = f ⊥ from rfl, hbot]; simp
  -- maximiser of the ratio
  let P : Set (ℕ × ℕ) := {p | ∃ X : Submodule F V, X ≠ ⊥ ∧ p = (f X, finrank F X)}
  have hPfin : P.Finite := by
    apply Set.Finite.subset
      ((Finset.range (Fintype.card G * finrank F V + 1)) ×ˢ (Finset.range (finrank F V + 1))).finite_toSet
    rintro p ⟨X, _, rfl⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hfle X), Nat.lt_succ_of_le (Submodule.finrank_le X)⟩
  have hPne : P.Nonempty := ⟨_, U, hU, rfl⟩
  obtain ⟨p0, ⟨U0, hU0, rfl⟩, hmax⟩ := Set.exists_max_image P (fun p => (p.1 : ℚ) / p.2) hPfin hPne
  have hpos : ∀ X : Submodule F V, X ≠ ⊥ → 0 < finrank F X := by
    intro X hX
    rcases Nat.eq_zero_or_pos (finrank F X) with h | h
    · exact absurd (Submodule.finrank_eq_zero.mp h) hX
    · exact h
  have hb0 := hpos U0 hU0
  have hB : ∀ X : Submodule F V, f X * finrank F U0 ≤ f U0 * finrank F X := by
    intro X
    by_cases hX : X = ⊥
    · subst hX; simp [hbot]
    · have h := hmax _ ⟨X, hX, rfl⟩
      simp only at h
      have hx := hpos X hX
      rw [div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hb0)] at h
      exact_mod_cast h
  let M : Submodule F V → Prop := fun X => f X * finrank F U0 = f U0 * finrank F X
  have hMsup : ∀ X, M X → ∀ Y, M Y → M (X ⊔ Y) := by
    intro X hX Y hY
    simp only [M] at hX hY ⊢
    have h1 := Nat.mul_le_mul_right (finrank F U0) (hsup X Y)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq X Y
    have h3 : f U0 * (finrank F ↥(X ⊔ Y) + finrank F ↥(X ⊓ Y)) = f U0 * (finrank F X + finrank F Y) := by
      rw [h2]
    have h4 := hB (X ⊓ Y)
    have h5 := hB (X ⊔ Y)
    apply le_antisymm h5
    nlinarith
  have hMT : M (⨆ g : G, U0.map (ρ g)) := by
    rw [← Finset.sup_univ_eq_iSup]
    apply Finset.sup_induction
    · simp [M, hbot]
    · exact hMsup
    · intro g _
      simp only [M]
      rw [hinv, hdim]
  have hTinv : ∀ (h : G) ⦃v : V⦄, v ∈ (⨆ g : G, U0.map (ρ g)) → ρ h v ∈ (⨆ g : G, U0.map (ρ g)) := by
    intro h v hv
    have h1 : (⨆ g : G, U0.map (ρ g)).map (ρ h) ≤ ⨆ g : G, U0.map (ρ g) := by
      rw [Submodule.map_iSup]
      apply iSup_le
      intro g
      rw [hmapmap]
      exact le_iSup (fun g : G => U0.map (ρ g)) (h * g)
    exact h1 (Submodule.mem_map_of_mem hv)
  have hU0T : U0 ≤ ⨆ g : G, U0.map (ρ g) := by
    have h1 := le_iSup (fun g : G => U0.map (ρ g)) 1
    simpa [Module.End.one_eq_id] using h1
  have hTtop : (⨆ g : G, U0.map (ρ g)) = ⊤ := by
    haveI := hρ
    rcases eq_bot_or_eq_top (⟨_, hTinv⟩ : Subrepresentation ρ) with h | h
    · have h' := congrArg Subrepresentation.toSubmodule h
      have h'' : (⨆ g : G, U0.map (ρ g)) = ⊥ := h'
      rw [h''] at hU0T
      exact absurd (le_bot_iff.mp hU0T) hU0
    · exact congrArg Subrepresentation.toSubmodule h
  rw [hTtop] at hMT
  simp only [M, htop, finrank_top] at hMT
  have hBU := hB U
  apply Nat.le_of_mul_le_mul_right _ hb0
  calc finrank F V * f U * finrank F U0 = finrank F V * (f U * finrank F U0) := by ring
    _ ≤ finrank F V * (f U0 * finrank F U) := Nat.mul_le_mul_left _ hBU
    _ = finrank F U * (Fintype.card G * finrank F W) * finrank F U0 := by
      rw [show finrank F V * (f U0 * finrank F U) = (f U0 * finrank F V) * finrank F U by ring, ← hMT]
      ring

theorem solution (F : Type*) [Field F] (G : Type*) [Group G] [Fintype G] (V : Type*)
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (ρ : Representation F G V)
    (hρ : ρ.IsIrreducible) (U W : Submodule F V) :
    (1 / (Fintype.card G : ℝ)) * ∑ g : G, (Module.finrank F ↥(U ⊓ W.map (ρ g)) : ℝ) ≤
      (Module.finrank F W : ℝ) / (Module.finrank F V : ℝ) * (Module.finrank F U : ℝ) := by
  have core := w14_AsymSpecConn_lemma_3_6_core F G V ρ hρ W U
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  by_cases hU : U = ⊥
  · subst hU
    have h0 : ∀ g : G, Module.finrank F ↥((⊥ : Submodule F V) ⊓ W.map (ρ g)) = 0 := fun g => by
      rw [bot_inf_eq]; exact finrank_bot F V
    simp [h0]
  have hn : (0 : ℝ) < Module.finrank F V := by
    have h1 : Module.finrank F U ≠ 0 := fun h => hU (Submodule.finrank_eq_zero.mp h)
    have h2 := Submodule.finrank_le U
    exact_mod_cast (by omega : 0 < Module.finrank F V)
  have core' : (Module.finrank F V : ℝ) * ∑ g : G, (Module.finrank F ↥(U ⊓ W.map (ρ g)) : ℝ) ≤
      Module.finrank F U * (Fintype.card G * Module.finrank F W) := by
    exact_mod_cast core
  rw [one_div, inv_mul_le_iff₀ hc,
    show (Fintype.card G : ℝ) * ((Module.finrank F W : ℝ) / (Module.finrank F V : ℝ) * (Module.finrank F U : ℝ))
      = (Module.finrank F U * (Fintype.card G * Module.finrank F W)) / (Module.finrank F V : ℝ) by
        field_simp,
    le_div_iff₀ hn]
  linarith
