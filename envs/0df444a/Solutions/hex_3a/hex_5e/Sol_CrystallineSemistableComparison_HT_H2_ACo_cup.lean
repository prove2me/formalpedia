-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.H2.ACo.cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:37:43.425404+00:00
-- url     : https://prove2.me/submissions/674d2a2d-9e2d-47fb-a1fd-ae86c29c537c

import Mathlib
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.H2
variable {K B B' E : Type} [Field K] [CommRing B] [CommRing B'] [CommRing E] [Algebra K B] [Algebra K B']
  {V V' V'' : ℕ → Type 1} [∀ a, AddCommGroup (V a)] [∀ a, Module K (V a)] [∀ a, AddCommGroup (V' a)] [∀ a, Module K (V' a)]
  [∀ a, AddCommGroup (V'' a)] [∀ a, Module K (V'' a)]
  {W : Type 1} [AddCommGroup W] [Module B W]
namespace CrystallineSemistableComparison.HT.H2
namespace ACo
theorem _root_.solution {W' W'' : Type 1} [AddCommGroup W'] [Module B W'] [AddCommGroup W''] [Module B W''] {θ : B →+* E}
    {μ : ∀ a, V a →ₛₗ[algebraMap K B] W} {μ' : ∀ a, V' a →ₛₗ[algebraMap K B] W'} {μ'' : ∀ a, V'' a →ₛₗ[algebraMap K B] W''}
    {r r' s : ℕ} {co : W →+ ∀ a, Dual K (V a) →+ E} {co' : W' →+ ∀ a, Dual K (V' a) →+ E} {co'' : W'' →+ ∀ a, Dual K (V'' a) →+ E}
    (h : ACo θ μ r co) (h' : ACo θ μ' r' co') (h'' : ACo θ μ'' s co'') (hs : r + r' = s) (o : K →+* E)
    (ho : ∀ k, θ (algebraMap K B k) = o k) (cu : W →ₗ[B] W' →ₗ[B] W'')
    (cV : ∀ {a a' c : ℕ}, a + a' = c → V a → V' a' → V'' c)
    (hV : ∀ {a a' c : ℕ} (e : a + a' = c), ∃ b : V a →ₗ[K] V' a' →ₗ[K] V'' c, ∀ x y, b x y = cV e x y)
    (hμ : ∀ {a a' c : ℕ} (e : a + a' = c), a ≤ r → a' ≤ r' → ∀ y y', cu (μ a y) (μ' a' y') = μ'' c (cV e y y'))
    {m m' : ℕ → ℕ} (b : ∀ a, Basis (Fin (m a)) K (V a)) (b' : ∀ a, Basis (Fin (m' a)) K (V' a)) (c : ℕ) (φ : Dual K (V'' c))
    (w : W) (w' : W') :
    co'' (cu w w') c φ = ∑ p : (Finset.HasAntidiagonal.antidiagonal c : Finset (ℕ × ℕ)), ∑ t, ∑ t',
      co w p.1.1 ((b p.1.1).coord t) * co' w' p.1.2 ((b' p.1.2).coord t') *
        o (φ (cV (Finset.HasAntidiagonal.mem_antidiagonal.1 p.2) (b p.1.1 t) (b' p.1.2 t'))) := by
  have hw : w ∈ Submodule.span B {w : W | ∃ a ≤ r, ∃ y, w = μ a y} := h.span ▸ trivial
  induction hw using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, AddMonoidHom.add_apply, hx, hy, add_mul, Finset.sum_add_distrib]
  | smul d x _ hx =>
    rw [map_smul, LinearMap.smul_apply, h''.smul, hx]
    simp only [h.smul, Finset.mul_sum, mul_assoc]
  | mem w hw =>
  obtain ⟨a, ha, y, rfl⟩ := hw
  have hw' : w' ∈ Submodule.span B {w : W' | ∃ a ≤ r', ∃ y, w = μ' a y} := h'.span ▸ trivial
  induction hw' using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, Pi.add_apply, AddMonoidHom.add_apply, hx, hy, add_mul, mul_add, Finset.sum_add_distrib]
  | smul d x _ hx =>
    rw [map_smul, h''.smul, hx]
    simp only [h'.smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | mem w' hw' =>
  obtain ⟨a', ha', y', rfl⟩ := hw'
  have hz : ∀ p : (Finset.HasAntidiagonal.antidiagonal c : Finset (ℕ × ℕ)), p.1 ≠ (a, a') → (∑ t, ∑ t',
      co (μ a y) p.1.1 ((b p.1.1).coord t) * co' (μ' a' y') p.1.2 ((b' p.1.2).coord t') *
        o (φ (cV (Finset.HasAntidiagonal.mem_antidiagonal.1 p.2) (b p.1.1 t) (b' p.1.2 t')))) = 0 := by
    intro p hp
    by_cases e : p.1.1 = a
    · have e' : p.1.2 ≠ a' := fun e' => hp (Prod.ext e e')
      simp [h'.diff _ _ e']
    · simp [h.diff _ _ e]
  by_cases e : a + a' = c
  · rw [hμ e ha ha', h''.same c (by omega), ho,
      Finset.sum_eq_single ⟨(a, a'), Finset.HasAntidiagonal.mem_antidiagonal.2 e⟩ (fun p _ hp => hz p fun e => hp (Subtype.ext e))
        (fun hh => absurd (Finset.mem_univ _) hh)]
    obtain ⟨β, hβ⟩ := hV e
    simp only [h.same a ha, h'.same a' ha', ho, ← hβ, ← map_mul, ← map_sum]
    congr 1
    conv_lhs => rw [← (b a).sum_repr y, ← (b' a').sum_repr y']
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Basis.coord_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · rw [hμ rfl ha ha', h''.diff c _ (Ne.symm e), AddMonoidHom.zero_apply]
    refine (Finset.sum_eq_zero fun p _ => hz p fun e' => e ?_).symm
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 p.2
    rw [e'] at this
    exact this
end ACo
end CrystallineSemistableComparison.HT.H2
