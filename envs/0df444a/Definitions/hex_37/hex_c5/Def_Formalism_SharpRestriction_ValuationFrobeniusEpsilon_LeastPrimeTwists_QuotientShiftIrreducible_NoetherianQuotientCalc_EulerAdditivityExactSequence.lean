-- Prove2me | Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
-- name    : Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:00:30.408137+00:00
-- url     : https://prove2.me/theorems/37c503b9-9fa1-5092-a16a-382307063a26
-- title:
--   Euler Additivity Exact Sequence
-- statement:
--   Definitions and structural lemmas for Euler Additivity Exact Sequence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/QuotientShiftIrreducible/NoetherianQuotientCalc/EulerAdditivityExactSequence.lean

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
namespace E1
section Gen
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
def cmp (F : GMod B R k) (h : DirectSum.IsInternal F.gr) (x : F.M) (m : Deg k) : F.M :=
  letI := h.chooseDecomposition
  (DirectSum.decompose F.gr x m : F.M)
theorem cmp_mem (F : GMod B R k) (h : DirectSum.IsInternal F.gr) (x : F.M) (m : Deg k) :
    cmp F h x m ∈ F.gr m := by
  let _ := h.chooseDecomposition
  exact (DirectSum.decompose F.gr x m).2
theorem cmp_of_mem (F : GMod B R k) (h : DirectSum.IsInternal F.gr) {x : F.M} {m : Deg k}
    (hx : x ∈ F.gr m) : cmp F h x m = x := by
  let _ := h.chooseDecomposition
  exact DirectSum.decompose_of_mem_same F.gr hx
theorem cmp_of_mem_ne (F : GMod B R k) (h : DirectSum.IsInternal F.gr) {x : F.M} {n m : Deg k}
    (hx : x ∈ F.gr n) (hn : n ≠ m) : cmp F h x m = 0 := by
  let _ := h.chooseDecomposition
  exact DirectSum.decompose_of_mem_ne F.gr hx hn
theorem cmp_zero (F : GMod B R k) (h : DirectSum.IsInternal F.gr) (m : Deg k) :
    cmp F h 0 m = 0 := by
  let _ := h.chooseDecomposition
  simp [cmp]
theorem cmp_add (F : GMod B R k) (h : DirectSum.IsInternal F.gr) (x y : F.M) (m : Deg k) :
    cmp F h (x + y) m = cmp F h x m + cmp F h y m := by
  let _ := h.chooseDecomposition
  simp [cmp]
theorem hom_cmp {G H : GMod B R k} (hG : DirectSum.IsInternal G.gr)
    (hH : DirectSum.IsInternal H.gr) (φ : G.M →ₗ[R] H.M)
    (hφ : ∀ m, ∀ x ∈ G.gr m, φ x ∈ H.gr m) (x : G.M) (m : Deg k) :
    cmp H hH (φ x) m = φ (cmp G hG x m) := by
  let _ := hG.chooseDecomposition
  induction x using DirectSum.Decomposition.inductionOn G.gr with
  | zero => rw [map_zero, cmp_zero, cmp_zero, map_zero]
  | @homogeneous n y =>
    by_cases hn : n = m
    · subst hn
      rw [cmp_of_mem _ _ y.2, cmp_of_mem _ _ (hφ _ _ y.2)]
    · rw [cmp_of_mem_ne _ _ y.2 hn, cmp_of_mem_ne _ _ (hφ _ _ y.2) hn, map_zero]
  | add a b ha hb => rw [map_add, cmp_add, cmp_add, map_add, ha, hb]
def sesHom {G H : GMod B R k} (hG : DirectSum.IsInternal G.gr)
    (hH : DirectSum.IsInternal H.gr) (φ : G.M →ₗ[R] H.M)
    (hφ : ∀ m, ∀ x ∈ G.gr m, φ x ∈ H.gr m) :
    SES (G.sub (LinearMap.ker φ)) G (H.sub (LinearMap.range φ)) where
  f := (LinearMap.ker φ).subtype
  g := φ.rangeRestrict
  inj := Subtype.val_injective
  surj := φ.surjective_rangeRestrict
  exact := by
    intro x
    constructor
    · intro hx
      exact ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext y.2
  f_gr := fun m => rfl
  g_gr := by
    intro m
    ext y
    obtain ⟨_, x, rfl⟩ := y
    constructor
    · intro hy
      have hy' : φ x ∈ H.gr m := hy
      refine ⟨cmp G hG x m, cmp_mem G hG x m, Subtype.ext ?_⟩
      show φ (cmp G hG x m) = φ x
      rw [← hom_cmp hG hH φ hφ, cmp_of_mem _ _ hy']
    · rintro ⟨z, hz, hzy⟩
      have h1 : φ z = φ x := congrArg Subtype.val hzy
      show φ x ∈ H.gr m
      rw [← h1]
      exact hφ m z hz
def topIso (H : GMod B R k) (N : Submodule R H.M) (hN : N = ⊤) : GIso (H.sub N) H where
  e := LinearEquiv.ofTop N hN
  map_gr m := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hN ▸ Submodule.mem_top⟩, hx, rfl⟩
end Gen
section Step
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
def annMap {G H : GMod B R k} (φ : G.M →ₗ[R] H.M) (s : R) (d : Deg k) :
    (G.ann s d).M →ₗ[R] (H.ann s d).M :=
  LinearMap.restrict φ (p := LinearMap.ker (LinearMap.lsmul R G.M s))
    (q := LinearMap.ker (LinearMap.lsmul R H.M s)) (by
      intro x hx
      have hx' : s • x = 0 := hx
      show s • φ x = 0
      rw [← map_smul, hx', map_zero])
def quotMap {G H : GMod B R k} (φ : G.M →ₗ[R] H.M) (s : R) :
    (G.quot s).M →ₗ[R] (H.quot s).M :=
  Submodule.mapQ (LinearMap.range (LinearMap.lsmul R G.M s))
    (LinearMap.range (LinearMap.lsmul R H.M s)) φ (by
      rintro _ ⟨x, rfl⟩
      exact ⟨φ x, (map_smul φ s x).symm⟩)
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)
def delta : (F''.ann s d).M →ₗ[R] (F'.quot s).M :=
  SnakeLemma.δ' (LinearMap.lsmul R F'.M s) (LinearMap.lsmul R F.M s) (LinearMap.lsmul R F''.M s)
    S.f S.g S.exact S.f S.g S.exact (by ext x; simp) (by ext x; simp)
    (LinearMap.ker (LinearMap.lsmul R F''.M s)).subtype (LinearMap.exact_subtype_ker_map _)
    (LinearMap.range (LinearMap.lsmul R F'.M s)).mkQ (LinearMap.exact_map_mkQ_range _)
    S.surj S.inj
end Step
end E1
end Formalism.MainNotions.V.Pf.V2.Calc


