-- Prove2me | Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:07:33.57063+00:00
-- url     : https://prove2.me/theorems/d4f14519-0745-592d-b41d-d4983099b318
-- title:
--   Lat Defs
-- statement:
--   Definitions and structural lemmas for Lat Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LevelChainValuations/LatDefs.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace CrystallineSemistableComparison.Pb.Lat
section Inj
variable {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B) {J : Ideal B} (δ : DividedPowers J)
def DPClosed : Prop := ∀ x : A, ι x ∈ J → ∀ n : ℕ, ∃ y : A, ι y = δ.dpow n (ι x)
variable {ι δ}
def dpowC (h : DPClosed ι δ) (n : ℕ) (x : A) : A := by
  classical exact if hx : ι x ∈ J then Classical.choose (h x hx n) else 0
theorem dpowC_spec (h : DPClosed ι δ) {n : ℕ} {x : A} (hx : ι x ∈ J) : ι (dpowC h n x) = δ.dpow n (ι x) := by
  rw [dpowC, dif_pos hx]; exact Classical.choose_spec (h x hx n)
def dpComap (hι : Function.Injective ι) (h : DPClosed ι δ) : DividedPowers (J.comap ι) where
  dpow := dpowC h
  dpow_null {n x} hx := by rw [dpowC, dif_neg (show ¬ ι x ∈ J from hx)]
  dpow_zero {x} hx := hι (by rw [dpowC_spec h hx, δ.dpow_zero hx, map_one])
  dpow_one {x} hx := hι (by rw [dpowC_spec h hx, δ.dpow_one hx])
  dpow_mem {n x} hn hx := by
    show ι _ ∈ J
    rw [dpowC_spec h hx]; exact δ.dpow_mem hn hx
  dpow_add {n x y} hx hy := hι (by
    have hxy : ι (x + y) ∈ J := by rw [map_add]; exact J.add_mem hx hy
    rw [dpowC_spec h hxy, map_add, δ.dpow_add hx hy, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, dpowC_spec h hx, dpowC_spec h hy])
  dpow_mul {n a x} hx := hι (by
    have hax : ι (a * x) ∈ J := by rw [map_mul]; exact J.mul_mem_left _ hx
    rw [dpowC_spec h hax, map_mul, δ.dpow_mul hx, map_mul, map_pow, dpowC_spec h hx])
  mul_dpow {m n x} hx := hι (by
    rw [map_mul, map_mul, dpowC_spec h hx, dpowC_spec h hx, dpowC_spec h hx, δ.mul_dpow hx, map_natCast])
  dpow_comp {m n x} hn hx := hι (by
    have h1 : ι (dpowC h n x) ∈ J := by rw [dpowC_spec h hx]; exact δ.dpow_mem hn hx
    rw [dpowC_spec h h1, dpowC_spec h hx, δ.dpow_comp hn hx, map_mul, map_natCast, dpowC_spec h hx])
end Inj
section Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
def η : B := ((l : ℚ) ^ M)⁻¹ • f ξ
def dpE (i : ℕ) : B := ((i.factorial : ℚ))⁻¹ • η f ξ l M ^ i
def sub : Subring B := Subring.closure (Set.range f ∪ Set.range (dpE f ξ l M))
def A : Type := ↥(sub f ξ l M)
instance : CommRing (A f ξ l M) := inferInstanceAs (CommRing ↥(sub f ξ l M))
def ι : A f ξ l M →+* B := (sub f ξ l M).subtype
theorem ι_injective : Function.Injective (ι f ξ l M) := Subtype.val_injective
def ofW : W →+* A f ξ l M := f.codRestrict (sub f ξ l M) fun w => Subring.subset_closure (Or.inl ⟨w, rfl⟩)
instance : Algebra W (A f ξ l M) := (ofW f ξ l M).toAlgebra
def dpA (i : ℕ) : A f ξ l M := ⟨dpE f ξ l M i, Subring.subset_closure (Or.inr ⟨i, rfl⟩)⟩
def IB : Ideal B := Ideal.span {f ξ}
def γB : DividedPowers (IB f ξ) := by classical exact DividedPowers.RatAlgebra.dividedPowers (IB f ξ)
def I : Ideal (A f ξ l M) := (IB f ξ).comap (ι f ξ l M)
def γ (h : DPClosed (ι f ξ l M) (γB f ξ)) : DividedPowers (I f ξ l M) := dpComap (ι_injective f ξ l M) h
def mapM {M M' : ℕ} (h : sub f ξ l M ≤ sub f ξ l M') : A f ξ l M →+* A f ξ l M' := Subring.inclusion h
structure Hyp (m : ℕ) : Prop where
  one_le : 1 ≤ m
  nil : f ξ ^ m = 0
  gr : ∀ i < m, ∀ (a : W) (b : B), f a * f ξ ^ i = f ξ ^ (i + 1) * b → ξ ∣ a
  dom : IsDomain (W ⧸ Ideal.span {ξ})
  val : ∀ x y : W ⧸ Ideal.span {ξ}, x ∣ y ∨ y ∣ x
  dv : ∀ x : W ⧸ Ideal.span {ξ}, x ≠ 0 → ∃ n : ℕ, x ∣ (l : W ⧸ Ideal.span {ξ}) ^ n
  l0 : (l : W ⧸ Ideal.span {ξ}) ≠ 0
  cpl : IsAdicComplete (Ideal.span {(l : W ⧸ Ideal.span {ξ})}) (W ⧸ Ideal.span {ξ})
  unit : ∀ n : ℕ, n ≠ 0 → ∃ (k : ℕ) (u : W), (n : W) * u = (l : W) ^ k
end Lat
section Map
variable {W B W' B' : Type} [CommRing W] [CommRing B] [Algebra ℚ B] [CommRing W'] [CommRing B'] [Algebra ℚ B']
  (f : W →+* B) (ξ : W) (f' : W' →+* B') (ξ' : W') (l M : ℕ)
def map (g : B →+* B') (h : ∀ x ∈ sub f ξ l M, g x ∈ sub f' ξ' l M) : A f ξ l M →+* A f' ξ' l M :=
  g.restrict (sub f ξ l M) (sub f' ξ' l M) h
end Map
end CrystallineSemistableComparison.Pb.Lat


