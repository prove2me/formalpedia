-- Prove2me | solution 1 for DemandTypeContracts.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:41:33.312901+00:00
-- url     : https://prove2.me/submissions/93a86657-a49b-4273-9476-ea4466b55e68

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

open DemandTypeContracts Finset

namespace P2DTC

def DemN (g : Finset (Fin 3) → ℕ) (c : Fin 3 → ℕ) (S : Finset (Fin 3)) : Prop :=
  ∀ T : Finset (Fin 3), g T + ∑ i ∈ S, c i ≤ g S + ∑ i ∈ T, c i

instance (g : Finset (Fin 3) → ℕ) (c : Fin 3 → ℕ) (S : Finset (Fin 3)) : Decidable (DemN g c S) :=
  inferInstanceAs (Decidable (∀ T : Finset (Fin 3), _))

lemma dem_iff (g : Finset (Fin 3) → ℕ) (c : Fin 3 → ℕ) (S : Finset (Fin 3)) :
    IsDemanded (fun S => (g S : ℝ)) (fun j => (c j : ℝ)) S ↔ DemN g c S := by
  unfold IsDemanded DemN buyerUtility bundleCost
  refine forall_congr' fun T => ?_
  rw [← Nat.cast_le (α := ℝ)]; push_cast
  constructor <;> intro h <;> linarith

def inc (c : Fin 3 → ℕ) (a : Fin 3) (d : ℕ) : Fin 3 → ℕ := fun j => c j + if j = a then d else 0

lemma opi (c : Fin 3 → ℕ) (a : Fin 3) (d : ℕ) :
    onePriceIncrease (fun j => (c j : ℝ)) a (d : ℝ) = fun j => ((inc c a d j : ℕ) : ℝ) := by
  funext j; simp only [onePriceIncrease, inc]; split_ifs <;> simp

def condG (A : Finset (Fin 3)) (a : Fin 3) (S T : Finset (Fin 3)) : Prop :=
  if a ∈ A then S ∩ (A \ {a}) ⊆ T ∧ T \ A ⊆ S else S \ (A ∪ {a}) ⊆ T ∧ T ∩ A ⊆ S

instance (A : Finset (Fin 3)) (a : Fin 3) (S T : Finset (Fin 3)) : Decidable (condG A a S T) := by
  unfold condG; infer_instance

def Wit (g : Finset (Fin 3) → ℕ) (A : Finset (Fin 3))
    (w : (Fin 3 → ℕ) × Fin 3 × ℕ × Finset (Fin 3)) : Prop :=
  DemN g w.1 w.2.2.2 ∧ ∀ T, DemN g (inc w.1 w.2.1 w.2.2.1) T → ¬ condG A w.2.1 w.2.2.2 T

instance (g : Finset (Fin 3) → ℕ) (A : Finset (Fin 3))
    (w : (Fin 3 → ℕ) × Fin 3 × ℕ × Finset (Fin 3)) : Decidable (Wit g A w) := by
  unfold Wit; infer_instance

lemma notGSC (g : Finset (Fin 3) → ℕ) (W : List ((Fin 3 → ℕ) × Fin 3 × ℕ × Finset (Fin 3)))
    (h : ∀ A : Finset (Fin 3), ∃ w ∈ W, Wit g A w) : ¬ IsGSC (fun S => (g S : ℝ)) := by
  rintro ⟨_, A, hA⟩
  obtain ⟨⟨c, a, d, S⟩, -, hS, hT⟩ := h A
  obtain ⟨T, hTd, hc⟩ := hA (fun j => (c j : ℝ)) a d S (fun i => by positivity) (by positivity)
    ((dem_iff g c S).2 hS)
  rw [opi, dem_iff] at hTd
  exact hT T hTd (by simpa [condG] using hc)

def UltraN (g : Finset (Fin 3) → ℕ) : Prop :=
  ∀ S T : Finset (Fin 3), S.card ≤ T.card → ∀ x ∈ S \ T, ∃ y ∈ T \ S,
    g S + g T ≤ g (insert y (S \ {x})) + g (insert x (T \ {y}))

instance (g : Finset (Fin 3) → ℕ) : Decidable (UltraN g) := by unfold UltraN; infer_instance

lemma ultra_iff (g : Finset (Fin 3) → ℕ) : IsUltra (fun S => (g S : ℝ)) ↔ UltraN g := by
  unfold IsUltra UltraN
  constructor
  · rintro ⟨-, h⟩ S T hc x hx
    obtain ⟨y, hy, h2⟩ := h S T hc x hx
    exact ⟨y, hy, by beta_reduce at h2; exact_mod_cast h2⟩
  · intro h
    refine ⟨fun S => by positivity, fun S T hc x hx => ?_⟩
    obtain ⟨y, hy, h2⟩ := h S T hc x hx
    exact ⟨y, hy, by beta_reduce; exact_mod_cast h2⟩

def SupN (g : Finset (Fin 3) → ℕ) : Prop :=
  ∀ (S T : Finset (Fin 3)) (j : Fin 3), S ⊆ T → j ∉ T →
    g (insert j S) + g T ≤ g (insert j T) + g S

instance (g : Finset (Fin 3) → ℕ) : Decidable (SupN g) := by unfold SupN; infer_instance

lemma sup_iff (g : Finset (Fin 3) → ℕ) : IsSupermodular (fun S => (g S : ℝ)) ↔ SupN g := by
  unfold IsSupermodular SupN
  constructor
  · rintro ⟨-, h⟩ S T j h1 h2
    have := h S T j h1 h2
    have : ((g (insert j S) + g T : ℕ) : ℝ) ≤ ((g (insert j T) + g S : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · intro h
    refine ⟨fun S => by positivity, fun S T j h1 h2 => ?_⟩
    have : ((g (insert j S) + g T : ℕ) : ℝ) ≤ ((g (insert j T) + g S : ℕ) : ℝ) := by
      exact_mod_cast h S T j h1 h2
    push_cast at this; linarith

def MonoN (g : Finset (Fin 3) → ℕ) : Prop := ∀ S T : Finset (Fin 3), S ⊆ T → g S ≤ g T

instance (g : Finset (Fin 3) → ℕ) : Decidable (MonoN g) := by unfold MonoN; infer_instance

lemma mono_iff (g : Finset (Fin 3) → ℕ) : MonotoneValuation (fun S => (g S : ℝ)) ↔ MonoN g := by
  unfold MonotoneValuation MonoN
  exact forall_congr' fun S => forall_congr' fun T => forall_congr' fun _ => Nat.cast_le

end P2DTC

open P2DTC

def gB2 (S : Finset (Fin 3)) : ℕ :=
  if S = {0, 2} then 4 else if S = {1, 2} then 4 else if S = Finset.univ then 6 else 0

theorem solution :
    ∃ f : Valuation 3, MonotoneValuation f ∧ IsUltra f ∧ ¬ IsGSC f ∧ ¬ IsSupermodular f := by
  refine ⟨fun S => (gB2 S : ℝ), (mono_iff _).2 (by decide), (ultra_iff _).2 (by decide),
    notGSC gB2
      [(![0,0,5], 0, 2, Finset.univ), (![0,0,5], 1, 2, Finset.univ), (![0,1,4], 0, 2, Finset.univ)]
      (by decide), fun h => absurd ((sup_iff _).1 h) (by decide)⟩
