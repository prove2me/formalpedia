-- Prove2me | Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2
-- name    : DSubmissionMultiscaleEndpointChart2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:53:14.197523+00:00
-- url     : https://prove2.me/theorems/1cd951fe-4a6d-5c53-811d-7a59edff5ed2
-- title:
--   D module Submission.Multiscale.EndpointChart
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_3a.hex_fa.Def_DSubmissionMultiscaleAmbient2

set_option autoImplicit false

/-! # One half-column of a free endpoint, for any coordinate map

`Θ` sends the active half-column (the query slot and the aux slots) injectively
into `Space Sym`. Its aux image is the kernel of a functional `ψ`. The chart
`e` reads the aux image at the symbols `τ i`, which are all the symbols except
`star`. The picked aux axes carry the transformed symbols `τ i` and
the rest are values. A partial Walsh along the picked axes after `e`, times the
route sign `σ`, is then the Walsh along the transformed coordinates of `Θ`, with
the values and spectators matched. The route reads the frequencies from the
picked axes and the values from the representative `rep`, so it uses no
inverse chart. -/

namespace Multiscale.EndpointChart
open OAI.PowerSaving.Binary Finset
noncomputable section

variable {Sym : Type} [Fintype Sym] [DecidableEq Sym] {a : ℕ}

/-- The data of one endpoint half. -/
structure Half (Sym : Type) [Fintype Sym] [DecidableEq Sym] (a : ℕ) where
  Θ : Space (Unit ⊕ Fin a) →ₗ[F] Space Sym
  inj : Function.Injective Θ
  τ : Fin a → Sym
  τinj : Function.Injective τ
  star : Sym
  τne : ∀ i, τ i ≠ star
  τsurj : ∀ s, s ≠ star → ∃ i, τ i = s
  ψ : Space Sym →ₗ[F] F
  ψΘ : ∀ x : Space (Fin a), ψ (Θ (Sum.elim 0 x)) = 0
  ψstar : ψ (eu star) = 1
  pick : Fin a → Prop
  [dec : DecidablePred pick]
  ψpick : ∀ i, pick i → ψ (eu (τ i)) = 0

attribute [instance] Half.dec

namespace Half
variable (E : Half Sym a) {m : ℕ} (j : Fin m)

/-- Transformed symbols. -/
def inT (s : Sym) : Prop := ∃ i, E.pick i ∧ E.τ i = s

instance : DecidablePred E.inT := fun _ => Classical.dec _

/-- The chart on the aux part. -/
def e (x : Space (Fin a)) : Space (Fin a) := fun i => E.Θ (Sum.elim 0 x) (E.τ i)

/-- A physical half: query bits, then aux bits. -/
abbrev Phys (m a : ℕ) := Space (Fin m ⊕ Fin a)

/-- The chart on a physical half keeps the query bits. -/
def chart (ζ : Phys m a) : Phys m a := Sum.elim (fun k => ζ (.inl k)) (E.e (fun i => ζ (.inr i)))

/-- Picked physical axes. -/
def pickω : Fin m ⊕ Fin a → Prop
  | .inl _ => False
  | .inr i => E.pick i

instance : DecidablePred (E.pickω (m := m)) := fun ω => by cases ω <;> unfold pickω <;> infer_instance

/-- The active half-column read at query `j`. -/
def act (ξ : Phys m a) : Space (Unit ⊕ Fin a) := Sum.elim (fun _ => ξ (.inl j)) (fun i => ξ (.inr i))

/-- Values on the non-picked aux axes. -/
def zero (ζ : Phys m a) : Space (Fin a) := fun i => if E.pick i then 0 else ζ (.inr i)

/-- The representative: the anchor image plus the aux image with the given
non-picked coordinates and zero picked coordinates. -/
def rep (ζ : Phys m a) : Space Sym :=
  let c := ∑ i, E.zero ζ i • eu (E.τ i)
  E.Θ (Sum.elim (fun _ => ζ (.inl j)) 0) + c + E.ψ c • eu E.star

/-- Frequencies on the transformed symbols. -/
def freq (ζ : Phys m a) : Space Sym := ∑ i, (if E.pick i then ζ (.inr i) else 0) • eu (E.τ i)

/-- Route sign. -/
def σ (ζ : Phys m a) : F := ∑ i, if E.pick i then ζ (.inr i) * E.rep j ζ (E.τ i) else 0

/-- Spectators. -/
def spect (ζ : Phys m a) : Space {k : Fin m // k ≠ j} := fun k => ζ (.inl k.1)

/-- The physical partial Walsh entry along the picked axes. -/
def halfEntry (ζ η : Phys m a) : ℂ :=
  if ∀ ω, ¬ E.pickω ω → η ω = ζ ω then
    sign (∑ ω, if E.pickω ω then ζ ω * η ω else 0) else 0

/-- The Walsh along the transformed coordinates of `Θ`, with matched values and spectators. -/
def target (ζ ξ : Phys m a) : ℂ :=
  if spect j ζ = spect j ξ ∧ ∀ s, ¬ E.inT s → E.rep j ζ s = E.Θ (act j ξ) s then
    sign (∑ s, if E.inT s then E.freq ζ s * E.Θ (act j ξ) s else 0) else 0

/-! ## Helper lemmas -/

theorem f2_eq {x y : F} (h : x + y = 0) : x = y := by
  have key : ∀ x y : F, x + y = 0 → x = y := by decide
  exact key x y h

/-- Lift of coordinates along `τ`. -/
def lift (z : Space (Fin a)) : Space Sym := ∑ i, z i • eu (E.τ i)

theorem lift_tau (z : Space (Fin a)) (k : Fin a) : E.lift z (E.τ k) = z k := by
  simp only [lift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eu]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [E.τinj.ne hi]
  · simp

theorem lift_star (z : Space (Fin a)) : E.lift z E.star = 0 := by
  simp only [lift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eu]
  exact Finset.sum_eq_zero fun i _ => by simp [E.τne i]

theorem lift_add (z w : Space (Fin a)) : E.lift (z + w) = E.lift z + E.lift w := by
  simp only [lift, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ψ_lift (z : Space (Fin a)) (h : ∀ i, ¬ E.pick i → z i = 0) :
    E.ψ (E.lift z) = 0 := by
  simp only [lift, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hp : E.pick i
  · rw [E.ψpick i hp, mul_zero]
  · rw [h i hp, zero_mul]

theorem cases_sym (s : Sym) : s = E.star ∨ ∃ k, E.τ k = s := by
  by_cases h : s = E.star
  · exact .inl h
  · exact .inr (E.τsurj s h)

theorem inT_tau (k : Fin a) : E.inT (E.τ k) ↔ E.pick k :=
  ⟨fun ⟨_, hi, he⟩ => E.τinj he ▸ hi, fun h => ⟨k, h, rfl⟩⟩

theorem notT_star : ¬ E.inT E.star := fun ⟨i, _, he⟩ => E.τne i he

theorem decomp (c : Space Sym) (hc : E.ψ c = 0) :
    c = E.lift (fun i => c (E.τ i)) + E.ψ (E.lift (fun i => c (E.τ i))) • eu E.star := by
  have h1 : c = E.lift (fun i => c (E.τ i)) + c E.star • eu E.star := by
    funext s
    rcases E.cases_sym s with rfl | ⟨k, rfl⟩
    · simp [lift_star, eu]
    · simp [lift_tau, eu, (E.τne k).symm]
  have h2 : c E.star = E.ψ (E.lift (fun i => c (E.τ i))) := by
    have := congrArg E.ψ h1
    rw [hc, map_add, map_smul, E.ψstar, smul_eq_mul, mul_one] at this
    exact (f2_eq this.symm).symm
  rw [← h2]; exact h1

theorem Θ0_eq (x : Space (Fin a)) :
    E.Θ (Sum.elim 0 x) = E.lift (E.e x) + E.ψ (E.lift (E.e x)) • eu E.star :=
  E.decomp _ (E.ψΘ x)

theorem e_injective : Function.Injective E.e := by
  intro x y h
  have h' : E.Θ (Sum.elim 0 x) = E.Θ (Sum.elim 0 y) := by rw [E.Θ0_eq, E.Θ0_eq, h]
  have := E.inj h'
  funext i; exact congrFun this (.inr i)

/-- The chart is a bijection of the aux part. -/
theorem e_bijective : Function.Bijective E.e :=
  ⟨E.e_injective, Finite.injective_iff_surjective.mp E.e_injective⟩

theorem e_add (x y : Space (Fin a)) : E.e (x + y) = E.e x + E.e y := by
  have h : (Sum.elim (0 : Unit → F) (x + y) : Space (Unit ⊕ Fin a)) =
      Sum.elim (0 : Unit → F) x + Sum.elim (0 : Unit → F) y := by
    funext u; cases u <;> simp
  funext i; simp only [e, h, map_add, Pi.add_apply]

theorem Θ_split (b : F) (x : Space (Fin a)) :
    E.Θ (Sum.elim (fun _ => b) x) = E.Θ (Sum.elim (fun _ => b) 0) + E.Θ (Sum.elim 0 x) := by
  rw [← map_add]; congr 1; funext u; cases u <;> simp

theorem Θ_tau (b : F) (x : Space (Fin a)) (k : Fin a) :
    E.Θ (Sum.elim (fun _ => b) x) (E.τ k) =
      E.Θ (Sum.elim (fun _ => b) 0) (E.τ k) + E.e x k := by
  rw [E.Θ_split b x]; rfl

theorem Θ_star (b : F) (x : Space (Fin a)) :
    E.Θ (Sum.elim (fun _ => b) x) E.star =
      E.Θ (Sum.elim (fun _ => b) 0) E.star + E.ψ (E.lift (E.e x)) := by
  rw [E.Θ_split b x, Pi.add_apply, E.Θ0_eq]; simp [lift_star, eu]

theorem rep_eq (ζ : Phys m a) : E.rep j ζ = E.Θ (Sum.elim (fun _ => ζ (.inl j)) 0) +
    E.lift (E.zero ζ) + E.ψ (E.lift (E.zero ζ)) • eu E.star := rfl

theorem rep_tau (ζ : Phys m a) (k : Fin a) :
    E.rep j ζ (E.τ k) = E.Θ (Sum.elim (fun _ => ζ (.inl j)) 0) (E.τ k) + E.zero ζ k := by
  rw [E.rep_eq]; simp [lift_tau, eu, (E.τne k).symm]

theorem rep_star (ζ : Phys m a) :
    E.rep j ζ E.star = E.Θ (Sum.elim (fun _ => ζ (.inl j)) 0) E.star +
      E.ψ (E.lift (E.zero ζ)) := by
  rw [E.rep_eq]; simp [lift_star, eu]

theorem rep_exists (ζ : Phys m a) :
    ∃ y, E.e y = E.zero ζ ∧ E.rep j ζ = E.Θ (Sum.elim (fun _ => ζ (.inl j)) y) := by
  obtain ⟨y, hy⟩ := E.e_bijective.2 (E.zero ζ)
  refine ⟨y, hy, ?_⟩
  rw [E.rep_eq, E.Θ_split _ y, E.Θ0_eq, hy, add_assoc]

theorem freq_off (ζ : Phys m a) (s : Sym) (h : ¬ E.inT s) : E.freq ζ s = 0 := by
  simp only [freq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eu]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hp : E.pick i
  · have : E.τ i ≠ s := fun he => h ⟨i, hp, he⟩
    simp [this]
  · simp [hp]

theorem cond_iff (ζ ξ : Phys m a) :
    (∀ ω, ¬ E.pickω ω → E.chart ξ ω = ζ ω) ↔
      (spect j ζ = spect j ξ ∧ ∀ s, ¬ E.inT s → E.rep j ζ s = E.Θ (act j ξ) s) := by
  have hact : act j ξ = Sum.elim (fun _ => ξ (.inl j)) (fun i => ξ (.inr i)) := rfl
  constructor
  · intro h
    have hq : ∀ k, ξ (.inl k) = ζ (.inl k) := fun k => h (.inl k) (fun h => h)
    have ha : ∀ i, ¬ E.pick i → E.e (fun i => ξ (.inr i)) i = ζ (.inr i) :=
      fun i hi => h (.inr i) hi
    refine ⟨funext fun k => (hq k.1).symm, fun s hs => ?_⟩
    rcases E.cases_sym s with rfl | ⟨k, rfl⟩
    · rw [E.rep_star, hact, E.Θ_star _ (fun i => ξ (.inr i)), hq j]
      have hsplit : E.e (fun i => ξ (.inr i)) =
          E.zero ζ + fun i => if E.pick i then E.e (fun i => ξ (.inr i)) i else 0 := by
        funext i; by_cases hp : E.pick i <;> simp [zero, hp, ha]
      rw [hsplit, E.lift_add, map_add, E.ψ_lift _ (fun i hi => if_neg hi), add_zero]
    · have hk : ¬ E.pick k := (E.inT_tau k).not.mp hs
      rw [E.rep_tau, hact, E.Θ_tau _ (fun i => ξ (.inr i)), hq j, ha k hk]
      simp [zero, hk]
  · rintro ⟨hs, hr⟩
    obtain ⟨y, hye, hy⟩ := E.rep_exists j ζ
    set xa : Space (Fin a) := fun i => ξ (.inr i) with hxa
    set δ := E.rep j ζ + E.Θ (act j ξ) with hδdef
    have hδ : ∀ s, ¬ E.inT s → δ s = 0 := fun s h => by
      simp only [hδdef, Pi.add_apply, hr s h, cancel]
    set t : Space (Fin a) := fun i => if E.pick i then δ (E.τ i) else 0 with ht
    obtain ⟨y', hy'⟩ := E.e_bijective.2 t
    have hΘy' : E.Θ (Sum.elim 0 y') = δ := by
      rw [E.Θ0_eq, hy', E.ψ_lift t (fun _ hi => if_neg hi), zero_smul, add_zero]
      funext s
      rcases E.cases_sym s with rfl | ⟨k, rfl⟩
      · rw [E.lift_star, hδ _ E.notT_star]
      · rw [E.lift_tau]
        by_cases hk : E.pick k
        · simp only [ht, if_pos hk]
        · simp only [ht, if_neg hk]
          exact (hδ _ ((E.inT_tau k).not.mpr hk)).symm
    have hδ' : δ = E.Θ (Sum.elim (fun _ => ζ (.inl j) + ξ (.inl j)) (y + xa)) := by
      rw [hδdef, hy, hact, ← map_add]; congr 1; funext u; cases u <;> rfl
    have heq := E.inj (hΘy'.trans hδ')
    have h0 : ζ (.inl j) + ξ (.inl j) = 0 := (congrFun heq (.inl ())).symm
    have hq : ζ (.inl j) = ξ (.inl j) := f2_eq h0
    have hya : y' = y + xa := funext fun i => congrFun heq (.inr i)
    have he : t = E.zero ζ + E.e xa := by rw [← hy', ← hye, ← E.e_add, hya]
    intro ω hω
    cases ω with
    | inl k =>
      show ξ (.inl k) = ζ (.inl k)
      by_cases hk : k = j
      · subst hk; exact hq.symm
      · exact (congrFun hs ⟨k, hk⟩).symm
    | inr i =>
      show E.e xa i = ζ (.inr i)
      have hi : ¬ E.pick i := hω
      have := congrFun he i
      simp only [ht, Pi.add_apply, zero, if_neg hi] at this
      exact (f2_eq this.symm).symm

theorem half_entry (ζ ξ : Phys m a) :
    E.halfEntry ζ (E.chart ξ) * sign (E.σ j ζ) = E.target j ζ ξ := by
  unfold halfEntry target
  by_cases hc : ∀ ω, ¬ E.pickω ω → E.chart ξ ω = ζ ω
  · have hc' := (E.cond_iff j ζ ξ).mp hc
    rw [if_pos hc, if_pos hc', ← sign_add]
    congr 1
    have hq : ξ (.inl j) = ζ (.inl j) := hc (.inl j) (fun h => h)
    have hact : act j ξ = Sum.elim (fun _ => ξ (.inl j)) (fun i => ξ (.inr i)) := rfl
    have hX : (∑ ω, if E.pickω ω then ζ ω * E.chart ξ ω else 0) =
        ∑ i, if E.pick i then ζ (.inr i) * E.e (fun i => ξ (.inr i)) i else 0 := by
      rw [Fintype.sum_sum_type]
      have h0 : (∑ k : Fin m, if E.pickω (Sum.inl k : Fin m ⊕ Fin a) then
          ζ (.inl k) * E.chart ξ (.inl k) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => if_neg (fun h => h)
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hp : E.pick i
      · rw [if_pos (show E.pickω (.inr i) from hp), if_pos hp]; rfl
      · rw [if_neg (show ¬ E.pickω (.inr i) from hp), if_neg hp]
    have hY : (∑ s, if E.inT s then E.freq ζ s * E.Θ (act j ξ) s else 0) =
        ∑ i, if E.pick i then ζ (.inr i) * E.Θ (act j ξ) (E.τ i) else 0 := by
      have h1 : ∀ s, (if E.inT s then E.freq ζ s * E.Θ (act j ξ) s else 0) =
          E.Θ (act j ξ) s * E.freq ζ s := fun s => by
        by_cases h : E.inT s
        · rw [if_pos h, mul_comm]
        · rw [if_neg h, E.freq_off ζ s h, mul_zero]
      simp_rw [h1]
      change dot (E.Θ (act j ξ)) (E.freq ζ) = _
      unfold freq
      rw [dot_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dot_smul_right, dot_eu_right]
      by_cases hp : E.pick i
      · rw [if_pos hp, if_pos hp, mul_comm]
      · rw [if_neg hp, if_neg hp, zero_mul]
    rw [hX, hY]
    unfold σ
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hp : E.pick i
    · rw [if_pos hp, if_pos hp, if_pos hp, E.rep_tau, hact, E.Θ_tau _ (fun i => ξ (.inr i)), hq]
      simp only [zero, if_pos hp, add_zero]
      ring
    · rw [if_neg hp, if_neg hp, if_neg hp, add_zero]
  · have hc' := mt (E.cond_iff j ζ ξ).mpr hc
    rw [if_neg hc, if_neg hc', zero_mul]

/-- The route data determine the physical half. -/
theorem route_inj (ζ ζ' : Phys m a) (hs : spect j ζ = spect j ζ')
    (hq : ζ (.inl j) = ζ' (.inl j))
    (hr : ∀ s, ¬ E.inT s → E.rep j ζ s = E.rep j ζ' s)
    (hf : ∀ i, E.pick i → ζ (.inr i) = ζ' (.inr i)) : ζ = ζ' := by
  funext ω
  cases ω with
  | inl k =>
    by_cases hk : k = j
    · subst hk; exact hq
    · exact congrFun hs ⟨k, hk⟩
  | inr i =>
    by_cases hp : E.pick i
    · exact hf i hp
    · have h := hr (E.τ i) ((E.inT_tau i).not.mpr hp)
      rw [E.rep_tau, E.rep_tau, hq] at h
      have h' := add_left_cancel h
      simpa [zero, hp] using h'

end Half
end
end Multiscale.EndpointChart

/-! ## Public consequences used by the composite -/

namespace Multiscale.EndpointChart
open OAI.PowerSaving.Binary Finset
noncomputable section

namespace Half
variable {Sym : Type} [Fintype Sym] [DecidableEq Sym] {a : ℕ} (E : Half Sym a) {m : ℕ} (j : Fin m)

/-- Matched values and spectators force the query bit. -/
theorem cond_query (ζ ξ : Phys m a) (hs : spect j ζ = spect j ξ)
    (hr : ∀ s, ¬ E.inT s → E.rep j ζ s = E.Θ (act j ξ) s) : ζ (.inl j) = ξ (.inl j) :=
  ((E.cond_iff j ζ ξ).mpr ⟨hs, hr⟩ (.inl j) (fun h => h)).symm

/-- The representative off the transformed symbols and the spectators determine
the query bit. -/
theorem rep_query (ζ ζ' : Phys m a) (hs : spect j ζ = spect j ζ')
    (hr : ∀ s, ¬ E.inT s → E.rep j ζ s = E.rep j ζ' s) : ζ (.inl j) = ζ' (.inl j) := by
  obtain ⟨y, -, hy⟩ := E.rep_exists j ζ'
  let ξ : Phys m a := Sum.elim (fun k => ζ' (.inl k)) y
  have hact : act j ξ = Sum.elim (fun _ => ζ' (.inl j)) y := by
    funext u; cases u <;> rfl
  exact E.cond_query j ζ ξ hs (fun s h => by rw [hr s h, hy, hact])

theorem freq_tau (ζ : Phys m a) (k : Fin a) :
    E.freq ζ (E.τ k) = if E.pick k then ζ (.inr k) else 0 :=
  E.lift_tau _ k

theorem inT_tau_iff (k : Fin a) : E.inT (E.τ k) ↔ E.pick k := E.inT_tau k

/-- Strengthened injectivity: spectators, frequencies on the transformed symbols
and the representative elsewhere determine the physical half. -/
theorem data_inj (ζ ζ' : Phys m a) (hs : spect j ζ = spect j ζ')
    (hf : ∀ s, E.inT s → E.freq ζ s = E.freq ζ' s)
    (hr : ∀ s, ¬ E.inT s → E.rep j ζ s = E.rep j ζ' s) : ζ = ζ' := by
  refine E.route_inj j ζ ζ' hs (E.rep_query j ζ ζ' hs hr) hr fun i hi => ?_
  have h := hf (E.τ i) ((E.inT_tau i).mpr hi)
  rwa [E.freq_tau, E.freq_tau, if_pos hi, if_pos hi] at h

end Half
end
end Multiscale.EndpointChart


