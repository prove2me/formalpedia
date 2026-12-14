-- Prove2me | solution 1 for ModFormPIR.proposition_12_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:30:32.605853+00:00
-- url     : https://prove2.me/submissions/bbed92d2-d7ba-4ea4-a145-18514d032086

import Mathlib
import Definitions.hex_94.hex_b6.Def_ModFormPIR_Witness

open Matrix

set_option autoImplicit false

open ModFormPIR

set_option linter.unusedSectionVars false

namespace P2M_0a9ccdae

variable {q : ℕ} [NeZero q]

theorem zeta_prim : IsPrimitiveRoot (zeta q) q := by
  unfold zeta
  exact Complex.isPrimitiveRoot_exp q (NeZero.ne q)

theorem zeta_pow_mod (n : ℕ) : zeta q ^ (n % q) = zeta q ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n q, pow_add, pow_mul, (zeta_prim (q := q)).pow_eq_one,
    one_pow, mul_one]

theorem zq_add (u v : ZMod q) : zq q (u + v) = zq q u * zq q v := by
  unfold zq
  rw [ZMod.val_add, zeta_pow_mod, pow_add]

theorem zq_zero : zq q (0 : ZMod q) = 1 := by
  simp [zq]

theorem zq_ne_one {s : ZMod q} (hs : s ≠ 0) : zq q s ≠ 1 := by
  unfold zq
  intro h
  rw [zeta_prim.pow_eq_one_iff_dvd] at h
  have hlt := ZMod.val_lt s
  have hne : s.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  exact hne (Nat.eq_zero_of_dvd_of_lt h hlt)

theorem csum (s : ZMod q) : ∑ c : ZMod q, zq q (c * s) = if s = 0 then (q : ℂ) else 0 := by
  split_ifs with hs
  · subst hs
    simp [zq_zero, ZMod.card]
  · have hshift : ∑ c : ZMod q, zq q s * zq q (c * s) = ∑ c : ZMod q, zq q (c * s) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod q)) _ _ (fun c => by
        simp only [Equiv.coe_addRight]
        rw [← zq_add]
        congr 1
        ring)
    have h1 : (zq q s - 1) * ∑ c : ZMod q, zq q (c * s) = 0 := by
      rw [sub_mul, Finset.mul_sum, hshift, one_mul, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h) (zq_ne_one hs)
    · exact h

theorem ind_eq (s : ZMod q) :
    (if s = 0 then (1 : ℂ) else 0) = (1 / (q : ℂ)) * ∑ c : ZMod q, zq q (c * s) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [csum]
  split_ifs
  · field_simp
  · simp

/-! ## Part 1: duality -/

theorem part1 (d : ℕ) (𝒜 : Finset (ZMod q)) (X : Set (Fin d → ZMod q))
    (h : ¬ ∃ c : (Fin d → ZMod q) → ZMod q → ℂ, IsDeltaExpansion (zeta q) c ∧
      HasSupport c X (𝒜 : Set (ZMod q))) :
    ∃ α : (Fin d → ZMod q) → ℂ, α 0 = 1 ∧ ∀ a ∈ 𝒜, IsOrthogonalOn α a X := by
  classical
  let vec : (Fin d → ZMod q) → ZMod q → ((Fin d → ZMod q) → ℂ) :=
    fun w t x => zeta q ^ (w ⬝ᵥ x + t * (x ⬝ᵥ x)).val
  let G : Set ((Fin d → ZMod q) → ℂ) := {u | ∃ w ∈ X, ∃ t ∈ 𝒜, u = vec w t}
  let W : Submodule ℂ ((Fin d → ZMod q) → ℂ) := Submodule.span ℂ G
  let δ : (Fin d → ZMod q) → ℂ := Pi.single 0 1
  have hrep : ∀ u ∈ W, ∃ c : (Fin d → ZMod q) → ZMod q → ℂ, HasSupport c X (𝒜 : Set (ZMod q)) ∧
      ∀ x, ∑ t, ∑ w, c w t * zeta q ^ (w ⬝ᵥ x + t * (x ⬝ᵥ x)).val = u x := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨w₀, hw₀, t₀, ht₀, rfl⟩ := hu
      refine ⟨fun w t => if t = t₀ then (if w = w₀ then 1 else 0) else 0, ?_, ?_⟩
      · intro w t hne
        by_cases ht : t = t₀
        · by_cases hw : w = w₀
          · subst ht hw
            exact ⟨hw₀, by simpa using ht₀⟩
          · simp [ht, hw] at hne
        · simp [ht] at hne
      · intro x
        simp [vec]
    | zero => exact ⟨0, fun w t h => absurd rfl h, fun x => by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨c₁, hs₁, he₁⟩ := hu
      obtain ⟨c₂, hs₂, he₂⟩ := hv
      refine ⟨c₁ + c₂, ?_, fun x => ?_⟩
      · intro w t hne
        by_cases h1 : c₁ w t = 0
        · have : c₂ w t ≠ 0 := by
            intro h2
            apply hne
            simp [h1, h2]
          exact hs₂ w t this
        · exact hs₁ w t h1
      · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, he₁, he₂]
    | smul r u _ hu =>
      obtain ⟨c, hs, he⟩ := hu
      refine ⟨r • c, ?_, fun x => ?_⟩
      · intro w t hne
        apply hs w t
        intro h0
        apply hne
        simp [h0]
      · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he]
  have hδ : δ ∉ W := by
    intro hδW
    obtain ⟨c, hs, he⟩ := hrep δ hδW
    apply h
    refine ⟨c, fun x => ?_, hs⟩
    rw [he x]
    by_cases hx : x = 0
    · subst hx
      simp [δ]
    · simp [δ, hx]
  obtain ⟨f, hfδ, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hδ inferInstance
  have hf0 : ∀ u ∈ W, f u = 0 := by
    intro u hu
    have : f u ∈ W.map f := Submodule.mem_map_of_mem hu
    rw [hfW] at this
    exact (Submodule.mem_bot ℂ).mp this
  have hfc : ∀ u : (Fin d → ZMod q) → ℂ, f u = ∑ x, u x * f (Pi.single x 1) := by
    intro u
    conv_lhs => rw [← Finset.univ_sum_single u]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    have : (Pi.single x (u x) : (Fin d → ZMod q) → ℂ) = u x • Pi.single x 1 := by
      funext y
      by_cases hy : y = x
      · subst hy
        simp
      · simp [hy]
    rw [this, map_smul, smul_eq_mul]
  refine ⟨fun x => f (Pi.single x 1) / f δ, ?_, ?_⟩
  · show f (Pi.single 0 1) / f δ = 1
    exact div_self hfδ
  · intro a ha z hz
    have hmem : vec z a ∈ W := Submodule.subset_span ⟨z, hz, a, ha, rfl⟩
    have h1 := hf0 _ hmem
    rw [hfc] at h1
    calc ∑ x, f (Pi.single x 1) / f δ * zq q (a * (x ⬝ᵥ x) + x ⬝ᵥ z)
        = (∑ x, vec z a x * f (Pi.single x 1)) / f δ := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro x _
          simp only [vec, zq]
          rw [dotProduct_comm z x, add_comm (x ⬝ᵥ z)]
          ring
      _ = 0 := by rw [h1, zero_div]

/-! ## Part 2: the symmetrized witnesses -/

theorem alphaJ_zero {d : ℕ} (i₀ : Fin d) (α : (Fin d → ZMod q) → ℂ) (J : ZMod q) :
    alphaJ i₀ α J 0 = (1 / (q : ℂ)) * ∑ b : ZMod q, zq q (-J * b) * α (fun _ => b) := by
  unfold alphaJ
  have e1 : (∑ i, (0 : Fin d → ZMod q) i) = 0 := by simp
  have e2 : zq q (-J * (0 : Fin d → ZMod q) i₀) = 1 := by simp [zq_zero]
  rw [e1, if_pos rfl, e2, one_mul, one_mul]
  simp only [Pi.zero_apply, zero_add]

theorem sumJ {d : ℕ} (i₀ : Fin d) (α : (Fin d → ZMod q) → ℂ) (hα0 : α 0 = 1) :
    ∑ J : ZMod q, alphaJ i₀ α J 0 = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  calc ∑ J : ZMod q, alphaJ i₀ α J 0
      = ∑ J : ZMod q, (1 / (q : ℂ)) * ∑ b : ZMod q, zq q (-J * b) * α (fun _ => b) :=
        Finset.sum_congr rfl (fun J _ => alphaJ_zero i₀ α J)
    _ = (1 / (q : ℂ)) * ∑ b : ZMod q, α (fun _ => b) * ∑ J : ZMod q, zq q (J * (-b)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro J _
        rw [show J * -b = -J * b by ring]
        ring
    _ = (1 / (q : ℂ)) * ∑ b : ZMod q, α (fun _ => b) * (if -b = 0 then (q : ℂ) else 0) := by
        simp only [csum]
    _ = (1 / (q : ℂ)) * (α (fun _ => 0) * q) := by
        congr 1
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ 0) h
    _ = 1 := by
        have : (fun _ : Fin d => (0 : ZMod q)) = 0 := rfl
        rw [this, hα0]
        field_simp

theorem alphaJ_support {d : ℕ} (i₀ : Fin d) (α : (Fin d → ZMod q) → ℂ) (J : ZMod q)
    (x : Fin d → ZMod q) (hx : ∑ i, x i ≠ 0) : alphaJ i₀ α J x = 0 := by
  unfold alphaJ
  rw [if_neg hx]
  ring

theorem alphaJ_shift {d : ℕ} (hd0 : (d : ZMod q) = 0) (i₀ : Fin d) (α : (Fin d → ZMod q) → ℂ)
    (J : ZMod q) (x : Fin d → ZMod q) :
    alphaJ i₀ α J x = alphaJ i₀ α J (fun i => x i + 1) := by
  have hsum : ∑ i, (x i + 1) = ∑ i, x i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hd0, add_zero]
  have hb : ∑ b : ZMod q, zq q (-J * b) * α (fun i => x i + 1 + b) =
      zq q J * ∑ b : ZMod q, zq q (-J * b) * α (fun i => x i + b) := by
    rw [Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.subRight (1 : ZMod q))
    intro b
    simp only [Equiv.subRight_apply]
    have e1 : (fun i => x i + 1 + (b - 1)) = (fun i => x i + b) := by
      funext i
      ring
    rw [e1, ← mul_assoc, ← zq_add, show J + -J * b = -J * (b - 1) by ring]
  have hz : zq q (-J * (x i₀ + 1)) * zq q J = zq q (-J * x i₀) := by
    rw [← zq_add]
    congr 1
    ring
  simp only [alphaJ]
  rw [hsum, hb, ← hz]
  ring

theorem dot_shift {d : ℕ} (y z : Fin d → ZMod q) (b : ZMod q) :
    (y - fun _ => b) ⬝ᵥ z = y ⬝ᵥ z - b * ∑ i, z i := by
  simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

theorem dot_shift_self {d : ℕ} (hd0 : (d : ZMod q) = 0) (y : Fin d → ZMod q) (b : ZMod q)
    (hy : ∑ i, y i = 0) : (y - fun _ => b) ⬝ᵥ (y - fun _ => b) = y ⬝ᵥ y := by
  simp only [dotProduct, Pi.sub_apply]
  have e : ∀ i, (y i - b) * (y i - b) = y i * y i - 2 * b * y i + b * b := fun i => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hy,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hd0]
  ring

theorem G_zero {d : ℕ} (i₀ : Fin d) (α : (Fin d → ZMod q) → ℂ) (J a : ZMod q)
    (z : Fin d → ZMod q)
    (hα : ∀ c : ZMod q, ∑ y, α y * zq q (a * (y ⬝ᵥ y) +
      y ⬝ᵥ ((fun i => z i + c) + Pi.single i₀ (-J))) = 0) :
    ∑ y : Fin d → ZMod q, (if ∑ i, y i = 0 then (1 : ℂ) else 0) * zq q (-J * y i₀) * α y *
      zq q (a * (y ⬝ᵥ y) + y ⬝ᵥ z) = 0 := by
  have hdot : ∀ y : Fin d → ZMod q, ∀ c : ZMod q,
      y ⬝ᵥ ((fun i => z i + c) + Pi.single i₀ (-J)) = y ⬝ᵥ z + c * ∑ i, y i + -J * y i₀ := by
    intro y c
    rw [dotProduct_add, dotProduct_single]
    simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  have hpt : ∀ (y : Fin d → ZMod q) (c : ZMod q),
      zq q (a * (y ⬝ᵥ y) + y ⬝ᵥ ((fun i => z i + c) + Pi.single i₀ (-J))) =
        zq q (c * ∑ i, y i) * zq q (-J * y i₀) * zq q (a * (y ⬝ᵥ y) + y ⬝ᵥ z) := by
    intro y c
    rw [← zq_add, ← zq_add, hdot]
    congr 1
    ring
  have e1 : ∀ y : Fin d → ZMod q, (if ∑ i, y i = 0 then (1 : ℂ) else 0) * zq q (-J * y i₀) *
      α y * zq q (a * (y ⬝ᵥ y) + y ⬝ᵥ z) = ∑ c : ZMod q, (1 / (q : ℂ)) *
        (α y * zq q (a * (y ⬝ᵥ y) + y ⬝ᵥ ((fun i => z i + c) + Pi.single i₀ (-J)))) := by
    intro y
    rw [ind_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [hpt]
    ring
  rw [Finset.sum_congr rfl (fun y _ => e1 y), Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro c _
  rw [← Finset.mul_sum, hα c, mul_zero]

theorem sum_shift {d : ℕ} (F : (Fin d → ZMod q) → ℂ) (b : ZMod q) :
    ∑ x, F x = ∑ y, F (y - fun _ => b) :=
  (Fintype.sum_equiv (Equiv.subRight (fun _ => b)) _ _ (fun _ => rfl)).symm

theorem subst_pt {d : ℕ} (hd0 : (d : ZMod q) = 0) (i₀ : Fin d) (α : (Fin d → ZMod q) → ℂ)
    (J a : ZMod q) (z : Fin d → ZMod q) (b : ZMod q) (y : Fin d → ZMod q) :
    (1 / (q : ℂ)) * ((if ∑ i, y i = 0 then (1 : ℂ) else 0) * zq q (-J * y i₀) * α y *
        zq q (a * (y ⬝ᵥ y) + y ⬝ᵥ z) * zq q (b * (-∑ i, z i))) =
      (1 / (q : ℂ)) * ((if ∑ i, ((y - fun _ => b : Fin d → ZMod q)) i = 0 then (1 : ℂ) else 0) *
        zq q (-J * ((y - fun _ => b : Fin d → ZMod q)) i₀) * zq q (-J * b) *
        α (fun i => ((y - fun _ => b : Fin d → ZMod q)) i + b) *
        zq q (a * ((y - fun _ => b) ⬝ᵥ (y - fun _ => b)) + (y - fun _ => b) ⬝ᵥ z)) := by
  have hs : ∑ i, ((y - fun _ => b : Fin d → ZMod q)) i = ∑ i, y i := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hd0, zero_mul, sub_zero]
  have hα' : (fun i => ((y - fun _ => b : Fin d → ZMod q)) i + b) = y := by
    funext i
    simp
  rw [hs, hα']
  by_cases hy : ∑ i, y i = 0
  · rw [if_pos hy, dot_shift_self hd0 y b hy, dot_shift]
    have e1 : zq q (-J * ((y - fun _ => b : Fin d → ZMod q)) i₀) * zq q (-J * b) = zq q (-J * y i₀) := by
      rw [← zq_add]
      congr 1
      simp only [Pi.sub_apply]
      ring
    have e2 : zq q (a * (y ⬝ᵥ y) + (y ⬝ᵥ z - b * ∑ i, z i)) =
        zq q (a * (y ⬝ᵥ y) + y ⬝ᵥ z) * zq q (b * (-∑ i, z i)) := by
      rw [← zq_add]
      congr 1
      ring
    rw [e2, ← e1]
    ring
  · rw [if_neg hy]
    ring

theorem alphaJ_orth {d : ℕ} (hd0 : (d : ZMod q) = 0) (i₀ : Fin d) (α : (Fin d → ZMod q) → ℂ)
    (J a : ZMod q) (z : Fin d → ZMod q)
    (hα : ∀ c : ZMod q, ∑ y, α y * zq q (a * (y ⬝ᵥ y) +
      y ⬝ᵥ ((fun i => z i + c) + Pi.single i₀ (-J))) = 0) :
    ∑ x, alphaJ i₀ α J x * zq q (a * (x ⬝ᵥ x) + x ⬝ᵥ z) = 0 := by
  have step1 : ∀ x : Fin d → ZMod q, alphaJ i₀ α J x * zq q (a * (x ⬝ᵥ x) + x ⬝ᵥ z) =
      ∑ b : ZMod q, (1 / (q : ℂ)) * ((if ∑ i, x i = 0 then (1 : ℂ) else 0) * zq q (-J * x i₀) *
        zq q (-J * b) * α (fun i => x i + b) * zq q (a * (x ⬝ᵥ x) + x ⬝ᵥ z)) := by
    intro x
    unfold alphaJ
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have step2 : ∀ b : ZMod q, ∑ x : Fin d → ZMod q, (1 / (q : ℂ)) *
      ((if ∑ i, x i = 0 then (1 : ℂ) else 0) * zq q (-J * x i₀) * zq q (-J * b) *
        α (fun i => x i + b) * zq q (a * (x ⬝ᵥ x) + x ⬝ᵥ z)) =
      ∑ y : Fin d → ZMod q, (1 / (q : ℂ)) * ((if ∑ i, y i = 0 then (1 : ℂ) else 0) *
        zq q (-J * y i₀) * α y * zq q (a * (y ⬝ᵥ y) + y ⬝ᵥ z) * zq q (b * (-∑ i, z i))) := by
    intro b
    refine (sum_shift _ b).trans (Finset.sum_congr rfl (fun y _ => ?_))
    exact (subst_pt hd0 i₀ α J a z b y).symm
  have step3 : ∀ b : ZMod q, ∑ y : Fin d → ZMod q, (1 / (q : ℂ)) *
      ((if ∑ i, y i = 0 then (1 : ℂ) else 0) * zq q (-J * y i₀) * α y *
        zq q (a * (y ⬝ᵥ y) + y ⬝ᵥ z) * zq q (b * (-∑ i, z i))) =
      (1 / (q : ℂ)) * zq q (b * (-∑ i, z i)) * ∑ y : Fin d → ZMod q,
        (if ∑ i, y i = 0 then (1 : ℂ) else 0) * zq q (-J * y i₀) * α y *
          zq q (a * (y ⬝ᵥ y) + y ⬝ᵥ z) := by
    intro b
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [Finset.sum_congr rfl (fun x _ => step1 x), Finset.sum_comm,
    Finset.sum_congr rfl (fun b _ => step2 b), Finset.sum_congr rfl (fun b _ => step3 b),
    G_zero i₀ α J a z hα]
  simp

end P2M_0a9ccdae

open P2M_0a9ccdae

theorem solution (q d : ℕ) [NeZero q] (hq : q.Prime) (hodd : Odd q) (hd : 1 ≤ d)
    (hqd : q ∣ d) (𝒜 : Finset (ZMod q)) (T : Set (Fin d → ZMod q))
    (hT : ∀ z ∈ T, ∀ b : ZMod q, (fun i => z i + b) ∈ T) (i₀ : Fin d) (hi₀ : (i₀ : ℕ) = 0)
    (S : Set (Fin d → ZMod q)) (hS : S = {y | ∃ z ∈ T, ∃ c : ZMod q, y = z + Pi.single i₀ c}) :
    (∀ X : Set (Fin d → ZMod q),
      (¬ ∃ c : (Fin d → ZMod q) → ZMod q → ℂ, IsDeltaExpansion (zeta q) c ∧
          HasSupport c X (𝒜 : Set (ZMod q))) →
      ∃ α : (Fin d → ZMod q) → ℂ, α 0 = 1 ∧ ∀ a ∈ 𝒜, IsOrthogonalOn α a X) ∧
    ∀ α : (Fin d → ZMod q) → ℂ, α 0 = 1 → (∀ a ∈ 𝒜, IsOrthogonalOn α a S) →
      (∃ J : ZMod q, alphaJ i₀ α J 0 ≠ 0) ∧
      ∀ J : ZMod q, alphaJ i₀ α J 0 ≠ 0 →
        IsNormalizedWitness (fun x => alphaJ i₀ α J x / alphaJ i₀ α J 0) ∧
        ∀ a ∈ 𝒜, IsOrthogonalOn (fun x => alphaJ i₀ α J x / alphaJ i₀ α J 0) a T := by
  have hd0 : (d : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff d q).mpr hqd
  refine ⟨fun X hX => part1 d 𝒜 X hX, fun α hα0 hαS => ⟨?_, fun J hJ => ⟨?_, ?_⟩⟩⟩
  · by_contra hne
    push Not at hne
    have h1 := sumJ i₀ α hα0
    rw [Finset.sum_eq_zero (fun J _ => hne J)] at h1
    exact zero_ne_one h1
  · refine ⟨?_, ?_, ?_⟩
    · show alphaJ i₀ α J 0 / alphaJ i₀ α J 0 = 1
      exact div_self hJ
    · intro x hx
      show alphaJ i₀ α J x / alphaJ i₀ α J 0 = 0
      rw [alphaJ_support i₀ α J x hx, zero_div]
    · intro x
      show alphaJ i₀ α J x / alphaJ i₀ α J 0 = alphaJ i₀ α J (fun i => x i + 1) / alphaJ i₀ α J 0
      rw [← alphaJ_shift hd0 i₀ α J x]
  · intro a ha z hz
    have hmain : ∑ x, alphaJ i₀ α J x * zq q (a * (x ⬝ᵥ x) + x ⬝ᵥ z) = 0 := by
      apply alphaJ_orth hd0 i₀ α J a z
      intro c
      apply hαS a ha
      rw [hS]
      exact ⟨fun i => z i + c, hT z hz c, -J, rfl⟩
    calc ∑ x, (fun x => alphaJ i₀ α J x / alphaJ i₀ α J 0) x * zq q (a * (x ⬝ᵥ x) + x ⬝ᵥ z)
        = (∑ x, alphaJ i₀ α J x * zq q (a * (x ⬝ᵥ x) + x ⬝ᵥ z)) / alphaJ i₀ α J 0 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro x _
          ring
      _ = 0 := by rw [hmain, zero_div]
