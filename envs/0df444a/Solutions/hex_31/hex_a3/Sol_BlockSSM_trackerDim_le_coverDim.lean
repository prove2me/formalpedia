-- Prove2me | solution 1 for BlockSSM.trackerDim_le_coverDim
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:23:32.018593+00:00
-- url     : https://prove2.me/submissions/b7b4f3be-1329-4412-a373-8c7a27ad37d5

import Mathlib
import Definitions.hex_c6.hex_bb.Def_BlockSSM_trackerDim
import Definitions.hex_20.hex_1e.Def_BlockSSM_coverDim

universe u

open BlockSSM

namespace P2M_31a39163

open BlockSSM Module

/-! ### A vector with trivial stabilizer -/

theorem exists_generic {H V : Type*} [Group H] [Finite H] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (hρ : Function.Injective ρ) :
    ∃ v : V, ∀ h : H, ρ h v = v → h = 1 := by
  classical
  have := Fintype.ofFinite H
  let p : {h : H // h ≠ 1} → Submodule ℂ V := fun h => LinearMap.ker (ρ h.1 - 1)
  have h₁ : ∀ i, p i ≠ ⊤ := by
    rintro ⟨h, hh⟩ hp
    apply hh
    apply hρ
    rw [map_one]
    refine LinearMap.ext fun v => ?_
    have : v ∈ p ⟨h, hh⟩ := hp ▸ Submodule.mem_top
    simpa [p, sub_eq_zero] using this
  have h₂ : ((Finset.univ : Finset {h : H // h ≠ 1}).card : ℕ∞) < ENat.card ℂ := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top _
  obtain ⟨v, -, hv⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p h₁ h₂)
  refine ⟨v, fun h hh => by_contra fun hne => hv ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨⟨h, hne⟩, Finset.mem_univ _, by simp [p, hh]⟩

/-! ### Decomposition into small invariant subspaces -/

section Decomp

variable {H V : Type*} [Group H] [AddCommGroup V] [Module ℂ V]

def Inv (ρ : Representation ℂ H V) (W : Submodule ℂ V) : Prop := ∀ h, ∀ x ∈ W, ρ h x ∈ W

def Dec (ρ : Representation ℂ H V) (b : ℕ∞) (U : Submodule ℂ V) (m : ℕ)
    (W : Fin m → Submodule ℂ V) : Prop :=
  (∀ i, Inv ρ (W i)) ∧ (∀ i, (finrank ℂ (W i) : ℕ∞) ≤ b) ∧ (∀ i, W i ≤ U) ∧
  (∀ x ∈ U, ∃ f : Fin m → V, (∀ i, f i ∈ W i) ∧ ∑ i, f i = x) ∧
  (∀ f : Fin m → V, (∀ i, f i ∈ W i) → ∑ i, f i = 0 → ∀ i, f i = 0)

theorem dec_bot (ρ : Representation ℂ H V) (b : ℕ∞) :
    Dec ρ b ⊥ 0 (fun i => i.elim0) := by
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, fun _ _ _ i => i.elim0⟩
  intro x hx
  rw [Submodule.mem_bot] at hx
  exact ⟨fun i => i.elim0, fun i => i.elim0, by simp [hx]⟩

theorem dec_cons (ρ : Representation ℂ H V) (b : ℕ∞) {U W₀ U' : Submodule ℂ V}
    (hW₀ : Inv ρ W₀) (hW₀b : (finrank ℂ W₀ : ℕ∞) ≤ b) (hW₀U : W₀ ≤ U) (hU'U : U' ≤ U)
    (hdisj : ∀ x, x ∈ W₀ → x ∈ U' → x = 0)
    (hspan : ∀ x ∈ U, ∃ a ∈ W₀, ∃ c ∈ U', a + c = x)
    {m : ℕ} {W : Fin m → Submodule ℂ V} (hW : Dec ρ b U' m W) :
    Dec ρ b U (m + 1) (Fin.cons W₀ W : Fin (m + 1) → Submodule ℂ V) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hW
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.cases ?_ ?_
    · simpa using hW₀
    · intro i; simpa using h1 i
  · refine Fin.cases ?_ ?_
    · rw [Fin.cons_zero]; exact hW₀b
    · intro i; rw [Fin.cons_succ]; exact h2 i
  · refine Fin.cases ?_ ?_
    · simpa using hW₀U
    · intro i; simpa using (h3 i).trans hU'U
  · intro x hx
    obtain ⟨a, ha, c, hc, rfl⟩ := hspan x hx
    obtain ⟨f, hf, hfc⟩ := h4 c hc
    refine ⟨Fin.cons a f, ?_, ?_⟩
    · refine Fin.cases ?_ ?_
      · simpa using ha
      · intro i; simpa using hf i
    · rw [Fin.sum_univ_succ]
      simp [hfc]
  · intro f hf hsum
    rw [Fin.sum_univ_succ] at hsum
    have hf0 : f 0 ∈ W₀ := by simpa using hf 0
    have hfs : ∀ i, f i.succ ∈ W i := fun i => by simpa using hf i.succ
    have hsU' : ∑ i : Fin m, f i.succ ∈ U' :=
      Submodule.sum_mem _ fun i _ => h3 i (hfs i)
    have h0 : f 0 = 0 := by
      apply hdisj _ hf0
      have : f 0 = -∑ i : Fin m, f i.succ := eq_neg_of_add_eq_zero_left hsum
      rw [this]
      exact U'.neg_mem hsU'
    have hs0 : ∑ i : Fin m, f i.succ = 0 := by
      rw [h0, zero_add] at hsum
      exact hsum
    refine Fin.cases h0 ?_
    exact h5 (fun i => f i.succ) hfs hs0

theorem exists_dec [Finite H] [FiniteDimensional ℂ V] (ρ : Representation ℂ H V) (b : ℕ∞)
    (hirr : IrrepDegreesLE ρ b) :
    ∀ (k : ℕ) (U : Submodule ℂ V), Inv ρ U → finrank ℂ U = k → ∃ m W, Dec ρ b U m W := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro U hU hk
  by_cases hUb : U = ⊥
  · subst hUb
    exact ⟨0, _, dec_bot ρ b⟩
  classical
  have hex : ∃ k', ∃ W : Submodule ℂ V, Inv ρ W ∧ W ≤ U ∧ W ≠ ⊥ ∧ finrank ℂ W = k' :=
    ⟨_, U, hU, le_rfl, hUb, rfl⟩
  obtain ⟨W₀, hW₀inv, hW₀U, hW₀ne, hW₀k⟩ := Nat.find_spec hex
  have hmin : ∀ W : Submodule ℂ V, Inv ρ W → W ≤ U → W ≠ ⊥ → Nat.find hex ≤ finrank ℂ W :=
    fun W h1 h2 h3 => Nat.find_min' hex ⟨W, h1, h2, h3, rfl⟩
  -- the subrepresentation `W₀` is irreducible
  let W₀' : Subrepresentation ρ := ⟨W₀, fun h v hv => hW₀inv h v hv⟩
  have hirred : W₀'.toRepresentation.IsIrreducible := by
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W₀).mp hW₀ne
    refine { exists_pair_ne := ⟨⊥, ⊤, fun hbt => hw0 ?_⟩, eq_bot_or_eq_top := fun X => ?_ }
    · have h1 : (⟨w, hw⟩ : W₀) ∈ (⊤ : Subrepresentation W₀'.toRepresentation).toSubmodule :=
        Submodule.mem_top
      rw [← hbt] at h1
      have h2 : (⟨w, hw⟩ : W₀) = 0 := (Submodule.mem_bot ℂ).mp h1
      exact congrArg Subtype.val h2
    · let X' : Submodule ℂ V := X.toSubmodule.map W₀.subtype
      have hX'inv : Inv ρ X' := by
        rintro h _ ⟨y, hy, rfl⟩
        exact ⟨W₀'.toRepresentation h y, X.apply_mem_toSubmodule h hy, rfl⟩
      have hX'W : X' ≤ W₀ := by
        rintro _ ⟨y, -, rfl⟩
        exact y.2
      by_cases hX'b : X' = ⊥
      · left
        apply Subrepresentation.ext
        show X.toSubmodule = (⊥ : Submodule ℂ W₀'.toSubmodule)
        rw [eq_bot_iff]
        intro y hy
        have : (y : V) ∈ X' := ⟨y, hy, rfl⟩
        rw [hX'b] at this
        exact (Submodule.mem_bot ℂ).mpr (Subtype.ext ((Submodule.mem_bot ℂ).mp this))
      · right
        have h1 := hmin X' hX'inv (hX'W.trans hW₀U) hX'b
        rw [hW₀k.symm] at h1
        have h2 : X' = W₀ := Submodule.eq_of_le_of_finrank_le hX'W h1
        apply Subrepresentation.ext
        show X.toSubmodule = (⊤ : Submodule ℂ W₀'.toSubmodule)
        rw [eq_top_iff]
        intro y _
        have : (y : V) ∈ X' := h2 ▸ y.2
        obtain ⟨z, hz, hzy⟩ := this
        have : z = y := Subtype.ext hzy
        exact this ▸ hz
  have hW₀b : (finrank ℂ W₀ : ℕ∞) ≤ b := hirr W₀' hirred
  -- Maschke
  have : NeZero (Nat.card H : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨C, hC⟩ := exists_isCompl W₀'
  have hinf : W₀ ⊓ C.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hC.inf_eq_bot
  have hsup : W₀ ⊔ C.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  let U' := U ⊓ C.toSubmodule
  have hU' : Inv ρ U' := fun h x hx => ⟨hU h x hx.1, C.apply_mem_toSubmodule h hx.2⟩
  have hdisj : ∀ x, x ∈ W₀ → x ∈ U' → x = 0 := by
    intro x h1 h2
    have : x ∈ W₀ ⊓ C.toSubmodule := ⟨h1, h2.2⟩
    rw [hinf] at this
    exact (Submodule.mem_bot ℂ).mp this
  have hspan : ∀ x ∈ U, ∃ a ∈ W₀, ∃ c ∈ U', a + c = x := by
    intro x hx
    have : x ∈ W₀ ⊔ C.toSubmodule := hsup ▸ Submodule.mem_top
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp this
    refine ⟨a, ha, c, ⟨?_, hc⟩, rfl⟩
    have := U.sub_mem hx (hW₀U ha)
    simpa using this
  have hlt : finrank ℂ U' < k := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₀ U'
    have h2 : W₀ ⊓ U' = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      exact (Submodule.mem_bot ℂ).mpr (hdisj x hx.1 hx.2)
    have h3 : W₀ ⊔ U' ≤ U := sup_le hW₀U inf_le_left
    have h4 := Submodule.finrank_mono h3
    have h5 : 0 < finrank ℂ W₀ := by
      rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      exact hW₀ne
    rw [h2, finrank_bot] at h1
    omega
  obtain ⟨m', W', hW'⟩ := ih _ hlt U' hU' rfl
  exact ⟨m' + 1, _, dec_cons ρ b hW₀inv hW₀b hW₀U inf_le_left hdisj hspan hW'⟩

end Decomp


/-! ### The tracker -/

section Track

variable {G : Type u} [Group G] {b : ℕ∞} {H : Type} [Group H] {d : ℕ}

theorem wordProd_cons (g : G) (s : List G) : wordProd (g :: s) = wordProd s * g := by
  simp [wordProd]

theorem phi_wordProd (φ : H →* G) (lift : G → H) (hlift : ∀ g, φ (lift g) = g) (s : List G) :
    φ (wordProd (s.map lift)) = wordProd s := by
  induction s with
  | nil => simp [wordProd]
  | cons g s ih => rw [List.map_cons, wordProd_cons, wordProd_cons, map_mul, ih, hlift]

noncomputable abbrev nW {m : ℕ} (W : Fin m → Submodule ℂ (Fin d → ℂ)) (i : Fin m) : ℕ := finrank ℂ (W i)

noncomputable def Psi {m : ℕ} (W : Fin m → Submodule ℂ (Fin d → ℂ)) :
    State (nW W) →ₗ[ℂ] (Fin d → ℂ) :=
  ∑ i, (W i).subtype ∘ₗ (finBasis ℂ (W i)).equivFun.symm.toLinearMap ∘ₗ
    (LinearMap.proj i : State (nW W) →ₗ[ℂ] (Fin (nW W i) → ℂ))

theorem Psi_apply {m : ℕ} (W : Fin m → Submodule ℂ (Fin d → ℂ)) (y : State (nW W)) :
    Psi W y = ∑ i, ((finBasis ℂ (W i)).equivFun.symm (y i) : Fin d → ℂ) := by
  simp [Psi]

theorem Psi_injective {m : ℕ} {W : Fin m → Submodule ℂ (Fin d → ℂ)}
    (hind : ∀ f : Fin m → (Fin d → ℂ), (∀ i, f i ∈ W i) → ∑ i, f i = 0 → ∀ i, f i = 0) :
    Function.Injective (Psi W) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker, Psi_apply] at hy
  have h := hind (fun i => ((finBasis ℂ (W i)).equivFun.symm (y i) : Fin d → ℂ))
    (fun i => Subtype.mem _) hy
  rw [Submodule.mem_bot]
  funext i
  have h1 : (finBasis ℂ (W i)).equivFun.symm (y i) = 0 := Subtype.ext (h i)
  rw [Pi.zero_apply]
  exact (LinearEquiv.map_eq_zero_iff _).mp h1

theorem Psi_surjective {m : ℕ} {W : Fin m → Submodule ℂ (Fin d → ℂ)}
    (hspan : ∀ x ∈ (⊤ : Submodule ℂ (Fin d → ℂ)),
      ∃ f : Fin m → (Fin d → ℂ), (∀ i, f i ∈ W i) ∧ ∑ i, f i = x) :
    Function.Surjective (Psi W) := by
  intro x
  obtain ⟨f, hf, rfl⟩ := hspan x Submodule.mem_top
  refine ⟨fun i => (finBasis ℂ (W i)).equivFun ⟨f i, hf i⟩, ?_⟩
  rw [Psi_apply]
  simp

noncomputable def Mblk {m : ℕ} (ρ : Representation ℂ H (Fin d → ℂ))
    (W : Fin m → Submodule ℂ (Fin d → ℂ)) (hinv : ∀ i, Inv ρ (W i)) (h : H) (i : Fin m) :
    Module.End ℂ (Fin (nW W i) → ℂ) :=
  (finBasis ℂ (W i)).equivFun.toLinearMap ∘ₗ (ρ h).restrict (hinv i h) ∘ₗ
    (finBasis ℂ (W i)).equivFun.symm.toLinearMap

theorem Psi_equiv {m : ℕ} (ρ : Representation ℂ H (Fin d → ℂ))
    (W : Fin m → Submodule ℂ (Fin d → ℂ)) (hinv : ∀ i, Inv ρ (W i)) (h : H)
    (y : State (nW W)) :
    ρ h (Psi W y) = Psi W (fun i => Mblk ρ W hinv h i (y i)) := by
  rw [Psi_apply, Psi_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Mblk, LinearMap.coe_restrict_apply]

open Classical in
noncomputable abbrev mkTracker {m : ℕ} (φ : H →* G) (ρ : Representation ℂ H (Fin d → ℂ))
    (W : Fin m → Submodule ℂ (Fin d → ℂ)) (hinv : ∀ i, Inv ρ (W i))
    (hn : ∀ i, (nW W i : ℕ∞) ≤ b) (lift : G → H) (y₀ : State (nW W)) (v : Fin d → ℂ) :
    Tracker G b where
  m := m
  n := nW W
  n_le := hn
  A g i := LinearMap.toMatrix' (Mblk ρ W hinv (lift g) i)
  c _ := 0
  h₀ := y₀
  dec y := if hy : ∃ h : H, ρ h v = Psi W y then φ hy.choose else 1

theorem mk_step {m : ℕ} (φ : H →* G) (ρ : Representation ℂ H (Fin d → ℂ))
    (W : Fin m → Submodule ℂ (Fin d → ℂ)) (hinv : ∀ i, Inv ρ (W i))
    (hn : ∀ i, (nW W i : ℕ∞) ≤ b) (lift : G → H) (y₀ : State (nW W)) (v : Fin d → ℂ)
    (g : G) (y : State (nW W)) :
    (mkTracker φ ρ W hinv hn lift y₀ v).step g y = fun i => Mblk ρ W hinv (lift g) i (y i) := by
  funext i
  show (LinearMap.toMatrix' (Mblk ρ W hinv (lift g) i)).mulVec (y i) + 0 = _
  rw [LinearMap.toMatrix'_mulVec, add_zero]

theorem mk_wordMap {m : ℕ} (φ : H →* G) (ρ : Representation ℂ H (Fin d → ℂ))
    (W : Fin m → Submodule ℂ (Fin d → ℂ)) (hinv : ∀ i, Inv ρ (W i))
    (hn : ∀ i, (nW W i : ℕ∞) ≤ b) (lift : G → H) (y₀ : State (nW W)) (v : Fin d → ℂ)
    (s : List G) (y : State (nW W)) :
    Psi W ((mkTracker φ ρ W hinv hn lift y₀ v).wordMap s y) =
      ρ (wordProd (s.map lift)) (Psi W y) := by
  induction s generalizing y with
  | nil =>
    show Psi W y = _
    simp [wordProd]
  | cons g s ih =>
    show Psi W ((mkTracker φ ρ W hinv hn lift y₀ v).wordMap s
      ((mkTracker φ ρ W hinv hn lift y₀ v).step g y)) = _
    rw [ih, mk_step, ← Psi_equiv, List.map_cons, wordProd_cons, map_mul, Module.End.mul_apply]

open Classical in
theorem mk_dec {m : ℕ} (φ : H →* G) (ρ : Representation ℂ H (Fin d → ℂ))
    (W : Fin m → Submodule ℂ (Fin d → ℂ)) (hinv : ∀ i, Inv ρ (W i))
    (hn : ∀ i, (nW W i : ℕ∞) ≤ b) (lift : G → H) (y₀ : State (nW W)) (v : Fin d → ℂ)
    (hstab : ∀ x y : H, ρ x v = ρ y v → x = y) (y : State (nW W)) (h : H)
    (hy : ρ h v = Psi W y) :
    (mkTracker φ ρ W hinv hn lift y₀ v).dec y = φ h := by
  have hex : ∃ h : H, ρ h v = Psi W y := ⟨h, hy⟩
  show (if hy : ∃ h : H, ρ h v = Psi W y then φ hy.choose else 1) = φ h
  rw [dif_pos hex]
  have h2 : ρ hex.choose v = ρ h v := hex.choose_spec.trans hy.symm
  rw [hstab _ _ h2]

theorem exists_tracker [Finite H] (φ : H →* G) (ρ : Representation ℂ H (Fin d → ℂ))
    (hφ : Function.Surjective φ) (hρ : Function.Injective ρ) (hirr : IrrepDegreesLE ρ b) :
    ∃ T : Tracker G b, T.Tracks ∧ T.IsFiniteState ∧ T.hiddenDim ≤ d := by
  obtain ⟨m, W, hinv, hn, -, hspan, hind⟩ :=
    exists_dec ρ b hirr _ ⊤ (fun _ _ _ => Submodule.mem_top) rfl
  obtain ⟨v, hv⟩ := exists_generic ρ hρ
  obtain ⟨y₀, hy₀⟩ := Psi_surjective hspan v
  have hlift : ∀ g, φ (Function.surjInv hφ g) = g := Function.surjInv_eq hφ
  have hstab : ∀ x y : H, ρ x v = ρ y v → x = y := by
    intro x y hxy
    have : ρ (y⁻¹ * x) v = v := by
      rw [map_mul, Module.End.mul_apply, hxy, ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, Module.End.one_apply]
    exact (inv_mul_eq_one.mp (hv _ this)).symm
  have hPsi : ∀ s, Psi W ((mkTracker φ ρ W hinv hn (Function.surjInv hφ) y₀ v).wordMap s y₀) =
      ρ (wordProd (s.map (Function.surjInv hφ))) v := fun s => by
    rw [mk_wordMap, hy₀]
  refine ⟨mkTracker φ ρ W hinv hn (Function.surjInv hφ) y₀ v, ?_, ?_, ?_⟩
  · intro s
    rw [mk_dec φ ρ W hinv hn _ y₀ v hstab _ _ (hPsi s).symm, phi_wordProd φ _ hlift]
  · have hsub : (mkTracker φ ρ W hinv hn (Function.surjInv hφ) y₀ v).reach ⊆
        Psi W ⁻¹' Set.range (fun h : H => ρ h v) := by
      rintro _ ⟨s, rfl⟩
      exact ⟨_, (hPsi s).symm⟩
    exact ((Set.finite_range _).preimage (Psi_injective hind).injOn).subset hsub
  · have h1 := LinearMap.finrank_le_finrank_of_injective (Psi_injective hind)
    have h2 : finrank ℂ (State (nW W)) =
        (mkTracker φ ρ W hinv hn (Function.surjInv hφ) y₀ v).hiddenDim := by
      simp [Tracker.hiddenDim, mkTracker, Module.finrank_pi_fintype]
    rw [finrank_fin_fun] at h1
    omega

end Track

end P2M_31a39163

open P2M_31a39163 in
theorem solution (G : Type u) [Group G] [Finite G] (b : ℕ∞) (hb : 1 ≤ b) :
    trackerDim G b ≤ coverDim G b := by
  apply le_sInf
  rintro _ ⟨d, rfl, H, _, _, φ, ρ, hφ, hρ, hirr⟩
  obtain ⟨T, hT, hTf, hdim⟩ := exists_tracker φ ρ hφ hρ hirr
  have h1 : trackerDim G b ≤ (T.hiddenDim : ℕ∞) := sInf_le ⟨T, hT, hTf, rfl⟩
  exact h1.trans (by exact_mod_cast hdim)
