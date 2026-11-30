-- Prove2me | solution 1 for SublinearPauli.Fidelity.biased_norm_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:09:42.474048+00:00
-- url     : https://prove2.me/submissions/0e434c27-4937-410c-b8a4-576c80387681

import Mathlib
import Theorems.hex_1a.hex_dd.Thm_SublinearPauli_Fidelity_born_expansion

open ClassicalShadow.Linear
open SublinearPauli.Fidelity

namespace ExAux

lemma sum_units (f : ℤˣ → ℝ) : ∑ u, f u = f 1 + f (-1) := by
  rw [Fintype.sum_eq_add 1 (-1) (by decide)]
  intro u hu
  rcases Int.units_eq_one_or u with h | h <;> simp_all

lemma chi_eq {N : ℕ} (S : Finset (Fin N)) (x : PSDPolyApprox.Cube N) :
    PSDPolyApprox.chi S x = ∏ j, (if j ∈ S then ((x j : ℤ) : ℝ) else 1) := by
  unfold PSDPolyApprox.chi
  rw [← Finset.prod_filter]
  congr 1
  ext j; simp

lemma char3 {N : ℕ} (A B C : Finset (Fin N)) :
    ∑ x : PSDPolyApprox.Cube N,
        PSDPolyApprox.chi A x * PSDPolyApprox.chi B x * PSDPolyApprox.chi C x =
      if A = _root_.symmDiff B C then (2 : ℝ) ^ N else 0 := by
  let g : Fin N → ℤˣ → ℝ := fun j u =>
    (if j ∈ A then ((u : ℤ) : ℝ) else 1) * (if j ∈ B then ((u : ℤ) : ℝ) else 1) *
      (if j ∈ C then ((u : ℤ) : ℝ) else 1)
  have h1 : ∀ x : PSDPolyApprox.Cube N,
      PSDPolyApprox.chi A x * PSDPolyApprox.chi B x * PSDPolyApprox.chi C x = ∏ j, g j (x j) := by
    intro x
    simp only [chi_eq, g, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum g]
  have h2 : ∀ j, ∑ u, g j u = if (j ∈ A ↔ j ∈ _root_.symmDiff B C) then (2 : ℝ) else 0 := by
    intro j
    rw [sum_units]
    simp only [g, Finset.mem_symmDiff]
    by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> by_cases hC : j ∈ C <;>
      simp [hA, hB, hC] <;> norm_num
  simp_rw [h2]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.ext_iff]

lemma char2 {N : ℕ} (A B : Finset (Fin N)) :
    ∑ x : PSDPolyApprox.Cube N, PSDPolyApprox.chi A x * PSDPolyApprox.chi B x =
      if A = B then (2 : ℝ) ^ N else 0 := by
  have h := char3 (∅ : Finset (Fin N)) A B
  have he : ∀ x : PSDPolyApprox.Cube N, PSDPolyApprox.chi (∅ : Finset (Fin N)) x = 1 := by
    intro x; simp [PSDPolyApprox.chi]
  simp only [he, one_mul] at h
  rw [h]
  congr 1
  apply propext
  constructor
  · intro h; exact (symmDiff_eq_bot.mp h.symm)
  · intro h; subst h; simp

lemma toLetter_ne (a : Axis) : a.toLetter ≠ Letter.I := by cases a <;> decide

lemma weight_restrict {N : ℕ} (B : PauliBasis N) (S : Finset (Fin N)) :
    weight (restrict B S) = S.card := by
  unfold weight restrict
  congr 1
  ext j
  by_cases h : j ∈ S <;> simp [h, toLetter_ne]

lemma restrict_symmDiff {N : ℕ} (B : PauliBasis N) (S S' : Finset (Fin N)) :
    SublinearPauli.Fidelity.symmDiff (restrict B S) (restrict B S') =
      restrict B (_root_.symmDiff S S') := by
  funext j
  unfold SublinearPauli.Fidelity.symmDiff restrict
  by_cases h : j ∈ S <;> by_cases h' : j ∈ S' <;> simp [h, h', Finset.mem_symmDiff, toLetter_ne]

/-- sum over finsets as sum over indicator functions -/
lemma sum_finset {N : ℕ} (f : Finset (Fin N) → ℝ) :
    ∑ S : Finset (Fin N), f S =
      ∑ s : Fin N → Bool, f (Finset.univ.filter (fun j => s j = true)) := by
  symm
  refine Fintype.sum_bijective (fun s : Fin N → Bool => Finset.univ.filter (fun j => s j = true))
    ⟨?_, ?_⟩ _ _ (fun _ => rfl)
  · intro s t h
    funext j
    have := congrArg (fun T : Finset (Fin N) => j ∈ T) h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    cases hs : s j <;> cases ht : t j <;> simp_all
  · intro S
    refine ⟨fun j => decide (j ∈ S), ?_⟩
    ext j; simp

def phi (p : Axis × Bool) : Letter := if p.2 then p.1.toLetter else Letter.I

lemma restrict_filter {N : ℕ} (B : PauliBasis N) (s : Fin N → Bool) :
    restrict B (Finset.univ.filter (fun j => s j = true)) = fun j => phi (B j, s j) := by
  funext j
  unfold restrict phi
  cases h : s j <;> simp [h]

lemma regroup {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (ψ : α → β) (N : ℕ)
    (H : (Fin N → β) → ℝ) :
    ∑ F : Fin N → α, H (fun j => ψ (F j)) =
      ∑ G : Fin N → β, (∏ j, ((Finset.univ.filter (fun a => ψ a = G j)).card : ℝ)) * H G := by
  have h1 : ∀ F : Fin N → α, H (fun j => ψ (F j)) =
      ∑ G : Fin N → β, (∏ j, if ψ (F j) = G j then (1 : ℝ) else 0) * H G := by
    intro F
    rw [Finset.sum_eq_single (fun j => ψ (F j))]
    · simp
    · intro G _ hG
      have : ∃ j, ψ (F j) ≠ G j := by
        by_contra hc
        push Not at hc
        exact hG (funext fun j => (hc j).symm)
      obtain ⟨j, hj⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
    · simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [← Fintype.prod_sum (fun j a => if ψ a = G j then (1 : ℝ) else 0)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.sum_boole]

end ExAux


open ClassicalShadow.Linear
open SublinearPauli.Fidelity

namespace ExAux

def psi2 (p : Axis × Bool × Bool) : Letter × Letter := (phi (p.1, p.2.1), phi (p.1, p.2.2))

lemma card_psi2 : ∀ L L' : Letter,
    (Finset.univ.filter (fun a => psi2 a = (L, L'))).card =
      if (L = L' ∨ L = Letter.I ∨ L' = Letter.I) then
        (if L = Letter.I ∧ L' = Letter.I then 3 else 1) else 0 := by
  decide

def bothI {N : ℕ} (Q Q' : PauliString N) : ℕ :=
  (Finset.univ.filter (fun j => Q j = Letter.I ∧ Q' j = Letter.I)).card

lemma prod_card_psi2 {N : ℕ} (Q Q' : PauliString N) :
    (∏ j, ((Finset.univ.filter (fun a => psi2 a = (Q j, Q' j))).card : ℝ)) =
      if Compatible Q Q' then (3 : ℝ) ^ (bothI Q Q') else 0 := by
  simp_rw [card_psi2]
  push_cast
  rw [Finset.prod_ite_zero]
  unfold Compatible bothI
  simp only [Finset.mem_univ, true_implies]
  congr 1
  rw [Finset.prod_ite]
  simp

lemma regroup_pairs {N : ℕ} (h : PauliString N → PauliString N → ℝ) :
    ∑ B : PauliBasis N, ∑ S : Finset (Fin N), ∑ S' : Finset (Fin N),
        h (restrict B S) (restrict B S') =
      ∑ Q : PauliString N, ∑ Q' : PauliString N,
        (if Compatible Q Q' then (3 : ℝ) ^ (bothI Q Q') else 0) * h Q Q' := by
  have step1 : ∀ B : PauliBasis N, ∑ S : Finset (Fin N), ∑ S' : Finset (Fin N),
      h (restrict B S) (restrict B S') =
        ∑ s : Fin N → Bool, ∑ s' : Fin N → Bool,
          h (fun j => phi (B j, s j)) (fun j => phi (B j, s' j)) := by
    intro B
    rw [sum_finset]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sum_finset]
    simp only [restrict_filter]
  simp_rw [step1]
  let e : (Fin N → Axis × Bool × Bool) ≃ PauliBasis N × (Fin N → Bool) × (Fin N → Bool) :=
    { toFun := fun F => (fun j => (F j).1, fun j => (F j).2.1, fun j => (F j).2.2)
      invFun := fun t j => (t.1 j, t.2.1 j, t.2.2 j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have step2 : ∑ B : PauliBasis N, ∑ s : Fin N → Bool, ∑ s' : Fin N → Bool,
        h (fun j => phi (B j, s j)) (fun j => phi (B j, s' j)) =
      ∑ F : Fin N → Axis × Bool × Bool,
        (fun G : Fin N → Letter × Letter => h (fun j => (G j).1) (fun j => (G j).2))
          (fun j => psi2 (F j)) := by
    symm
    rw [Fintype.sum_equiv e (fun F => (fun G : Fin N → Letter × Letter =>
        h (fun j => (G j).1) (fun j => (G j).2)) (fun j => psi2 (F j)))
      (fun t => h (fun j => phi (t.1 j, t.2.1 j)) (fun j => phi (t.1 j, t.2.2 j))) (fun F => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Fintype.sum_prod_type]
  rw [step2, regroup psi2 N (fun G => h (fun j => (G j).1) (fun j => (G j).2))]
  let e2 : (Fin N → Letter × Letter) ≃ PauliString N × PauliString N :=
    { toFun := fun G => (fun j => (G j).1, fun j => (G j).2)
      invFun := fun t j => (t.1 j, t.2 j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e2 _ (fun t => (if Compatible t.1 t.2 then (3 : ℝ) ^ (bothI t.1 t.2) else 0) *
      h t.1 t.2)]
  · rw [Fintype.sum_prod_type]
  · intro G
    simp only [e2, Equiv.coe_fn_mk]
    rw [← prod_card_psi2]

end ExAux

namespace ExAux

def numI {N : ℕ} (Q : PauliString N) : ℕ := (Finset.univ.filter (fun j => Q j = Letter.I)).card

lemma numI_add_weight {N : ℕ} (Q : PauliString N) : numI Q + weight Q = N := by
  unfold numI weight
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have : ∀ j : Fin N, ((if Q j = Letter.I then 1 else 0) + if Q j ≠ Letter.I then 1 else 0) = 1 := by
    intro j; by_cases h : Q j = Letter.I <;> simp [h]
  simp_rw [this]; simp

lemma count_identity {N : ℕ} (Q Q' : PauliString N) (hc : Compatible Q Q') :
    bothI Q Q' + numI (inter Q Q') = numI Q + numI Q' := by
  unfold bothI numI
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold inter
  rcases hc j with h | h | h
  · by_cases hI : Q j = Letter.I <;> simp [h, hI]
  · by_cases hI : Q' j = Letter.I <;> simp [h, hI, eq_comm]
  · by_cases hI : Q j = Letter.I <;> simp [h, hI]

lemma regroup_single {N : ℕ} (h : PauliString N → ℝ) :
    ∑ B : PauliBasis N, ∑ S : Finset (Fin N), h (restrict B S) =
      ∑ Q : PauliString N, (3 : ℝ) ^ (numI Q) * h Q := by
  have step1 : ∀ B : PauliBasis N, ∑ S : Finset (Fin N), h (restrict B S) =
        ∑ s : Fin N → Bool, h (fun j => phi (B j, s j)) := by
    intro B
    rw [sum_finset]
    simp only [restrict_filter]
  simp_rw [step1]
  let e : (Fin N → Axis × Bool) ≃ PauliBasis N × (Fin N → Bool) :=
    { toFun := fun F => (fun j => (F j).1, fun j => (F j).2)
      invFun := fun t j => (t.1 j, t.2 j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have step2 : ∑ B : PauliBasis N, ∑ s : Fin N → Bool, h (fun j => phi (B j, s j)) =
      ∑ F : Fin N → Axis × Bool, h (fun j => phi (F j)) := by
    symm
    rw [Fintype.sum_equiv e (fun F => h (fun j => phi (F j)))
      (fun t => h (fun j => phi (t.1 j, t.2 j))) (fun F => rfl)]
    rw [Fintype.sum_prod_type]
  rw [step2, regroup phi N h]
  refine Finset.sum_congr rfl fun Q _ => ?_
  congr 1
  have hc : ∀ L : Letter, (Finset.univ.filter (fun a => phi a = L)).card =
      if L = Letter.I then 3 else 1 := by decide
  simp_rw [hc]
  push_cast
  rw [Finset.prod_ite]
  simp [numI]

end ExAux


open ClassicalShadow.Linear
open SublinearPauli.Fidelity

namespace ExAux

lemma c_sq (N : ℕ) : (1 / Real.sqrt ((2 : ℝ) ^ N)) ^ 2 * (2 : ℝ) ^ N = 1 := by
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp

lemma overlap_eq {N : ℕ} (O : Op N) (B : PauliBasis N) (x : PSDPolyApprox.Cube N) :
    overlapStat O B x = (1 / Real.sqrt ((2 : ℝ) ^ N)) *
      ∑ S : Finset (Fin N), (coeff O (restrict B S) / (3 : ℝ) ^ (N - S.card)) *
        PSDPolyApprox.chi S x := by
  unfold overlapStat
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

lemma perB {N : ℕ} (σ O : Op N) (B : PauliBasis N) :
    ∑ x : PSDPolyApprox.Cube N, bornProb σ B x * overlapStat O B x ^ 2 =
      (1 / Real.sqrt ((2 : ℝ) ^ N)) * ∑ S : Finset (Fin N), ∑ S' : Finset (Fin N),
        (coeff O (restrict B S) / (3 : ℝ) ^ (N - S.card)) *
          (coeff O (restrict B S') / (3 : ℝ) ^ (N - S'.card)) *
            coeff σ (restrict B (_root_.symmDiff S S')) := by
  set c := 1 / Real.sqrt ((2 : ℝ) ^ N) with hc
  set a : Finset (Fin N) → ℝ := fun S => coeff O (restrict B S) / (3 : ℝ) ^ (N - S.card) with ha
  set b : Finset (Fin N) → ℝ := fun T => coeff σ (restrict B T) with hb
  have h1 : ∀ x : PSDPolyApprox.Cube N, bornProb σ B x * overlapStat O B x ^ 2 =
      c ^ 3 * ∑ S : Finset (Fin N), ∑ S' : Finset (Fin N), ∑ T : Finset (Fin N),
        a S * a S' * b T * (PSDPolyApprox.chi T x * PSDPolyApprox.chi S x *
          PSDPolyApprox.chi S' x) := by
    intro x
    rw [born_expansion, overlap_eq]
    rw [← hc]
    have : (c * ∑ T : Finset (Fin N), coeff σ (restrict B T) * PSDPolyApprox.chi T x) *
        (c * ∑ S : Finset (Fin N), a S * PSDPolyApprox.chi S x) ^ 2 =
        c ^ 3 * ((∑ S : Finset (Fin N), a S * PSDPolyApprox.chi S x) *
          (∑ S' : Finset (Fin N), a S' * PSDPolyApprox.chi S' x) *
          (∑ T : Finset (Fin N), b T * PSDPolyApprox.chi T x)) := by ring
    rw [this]
    congr 1
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    ring
  simp_rw [h1]
  rw [← Finset.mul_sum]
  have h2 : ∑ x : PSDPolyApprox.Cube N, ∑ S : Finset (Fin N), ∑ S' : Finset (Fin N),
      ∑ T : Finset (Fin N), a S * a S' * b T * (PSDPolyApprox.chi T x * PSDPolyApprox.chi S x *
          PSDPolyApprox.chi S' x) =
      ∑ S : Finset (Fin N), ∑ S' : Finset (Fin N), a S * a S' * b (_root_.symmDiff S S') *
        (2 : ℝ) ^ N := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, char3]
    simp
  rw [h2]
  have h3 : c ^ 3 * ∑ S : Finset (Fin N), ∑ S' : Finset (Fin N),
      a S * a S' * b (_root_.symmDiff S S') * (2 : ℝ) ^ N =
      c * (c ^ 2 * (2 : ℝ) ^ N) * ∑ S : Finset (Fin N), ∑ S' : Finset (Fin N),
        a S * a S' * b (_root_.symmDiff S S') := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    ring
  rw [h3, hc, c_sq, mul_one]

end ExAux

theorem solution {N : ℕ} (σ O : Op N) :
    biasedNorm σ O = (1 / Real.sqrt ((2 : ℝ) ^ N)) *
      ∑ Q : PauliString N, ∑ Q' : PauliString N,
        if Compatible Q Q' then
          coeff O Q * coeff O Q' * coeff σ (SublinearPauli.Fidelity.symmDiff Q Q') /
            (3 : ℝ) ^ (N - weight (inter Q Q'))
        else 0 := by
  unfold biasedNorm
  simp_rw [ExAux.perB]
  rw [← Finset.mul_sum]
  congr 1
  let h : PauliString N → PauliString N → ℝ := fun Q Q' =>
    coeff O Q / (3 : ℝ) ^ (N - weight Q) * (coeff O Q' / (3 : ℝ) ^ (N - weight Q')) *
      coeff σ (SublinearPauli.Fidelity.symmDiff Q Q')
  have hre : ∀ B : PauliBasis N, ∀ S S' : Finset (Fin N),
      coeff O (restrict B S) / (3 : ℝ) ^ (N - S.card) *
        (coeff O (restrict B S') / (3 : ℝ) ^ (N - S'.card)) *
          coeff σ (restrict B (_root_.symmDiff S S')) = h (restrict B S) (restrict B S') := by
    intro B S S'
    simp only [h, ExAux.weight_restrict, ExAux.restrict_symmDiff]
  simp_rw [hre]
  rw [ExAux.regroup_pairs h]
  refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun Q' _ => ?_
  by_cases hc : Compatible Q Q'
  · simp only [hc, if_true, h]
    have hci := ExAux.count_identity Q Q' hc
    have w1 := ExAux.numI_add_weight Q
    have w2 := ExAux.numI_add_weight Q'
    have w3 := ExAux.numI_add_weight (inter Q Q')
    have e1 : N - weight Q = ExAux.numI Q := by omega
    have e2 : N - weight Q' = ExAux.numI Q' := by omega
    have e3 : N - weight (inter Q Q') = ExAux.numI (inter Q Q') := by omega
    rw [e1, e2, e3]
    have hpow : (3 : ℝ) ^ (ExAux.bothI Q Q') * (3 : ℝ) ^ (ExAux.numI (inter Q Q')) =
        (3 : ℝ) ^ (ExAux.numI Q) * (3 : ℝ) ^ (ExAux.numI Q') := by
      rw [← pow_add, ← pow_add, hci]
    field_simp
    linear_combination (coeff O Q * coeff O Q' * coeff σ (SublinearPauli.Fidelity.symmDiff Q Q')) * hpow
  · simp [hc]

