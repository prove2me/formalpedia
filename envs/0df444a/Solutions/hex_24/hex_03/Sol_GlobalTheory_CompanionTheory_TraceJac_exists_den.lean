-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TraceJac.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:44:51.664681+00:00
-- url     : https://prove2.me/submissions/edfc683b-66e4-4043-9cc6-afa4c0a065b5

import Mathlib
import Definitions.hex_be.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac
namespace GlobalTheory.CompanionTheory.TraceJac
theorem _root_.solution {R S L : Type*} [CommRing R] [CommRing S] [IsDomain S] [Field L] [Algebra R S]
    [Algebra S L] [IsFractionRing S L] [Algebra R L] [IsScalarTower R S L] [Module.Finite R S]
    (E : Derivation ℤ L L) (hE : ∀ r : R, ∃ r' : R, E (algebraMap R L r) = algebraMap R L r') :
    ∃ δ : S, δ ≠ 0 ∧ ∀ x : S, ∃ y : S,
      algebraMap S L δ * E (algebraMap S L x) = algebraMap S L y := by
  classical
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := S)
  have hfrac : ∀ i, ∃ a d : S, d ≠ 0 ∧ E (algebraMap S L (s i)) = algebraMap S L a / algebraMap S L d := by
    intro i
    obtain ⟨a, d, hd, h⟩ := IsFractionRing.div_surjective (A := S) (E (algebraMap S L (s i)))
    exact ⟨a, d, nonZeroDivisors.ne_zero hd, h.symm⟩
  choose a d hd0 hd using hfrac
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.mpr (fun i _ => hd0 i), fun x => ?_⟩
  have hx : x ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine ⟨(∏ j ∈ Finset.univ.erase i, d j) * a i, ?_⟩
    have hdi : algebraMap S L (d i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective S L)).mpr (hd0 i)
    rw [hd i, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i), map_mul, map_mul]
    field_simp
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨y', hy'⟩ := hy
    obtain ⟨z', hz'⟩ := hz
    exact ⟨y' + z', by rw [map_add, map_add, mul_add, hy', hz', map_add]⟩
  | smul r y _ hy =>
    obtain ⟨y', hy'⟩ := hy
    obtain ⟨r', hr'⟩ := hE r
    refine ⟨algebraMap R S r * y' + y * (∏ i, d i) * algebraMap R S r', ?_⟩
    have e1 : algebraMap S L (r • y) = algebraMap R L r * algebraMap S L y := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    rw [e1, Derivation.leibniz, hr', smul_eq_mul, smul_eq_mul]
    simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply, ← hy']
    ring
end GlobalTheory.CompanionTheory.TraceJac
