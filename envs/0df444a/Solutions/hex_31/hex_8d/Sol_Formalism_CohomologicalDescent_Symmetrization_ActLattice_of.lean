-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.ActLattice_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T04:35:15.968796+00:00
-- url     : https://prove2.me/submissions/3e104179-195d-4211-a081-20a27237e80a

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_1f.hex_39.Thm_Formalism_CohomologicalDescent_Symmetrization_symmetric_action_eq_symMap
import Theorems.hex_aa.hex_f9.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_single_eq_wordProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
theorem cont_surj_aux {ι : Type} {n : ℕ} (m : Sym ι n) : ∃ g : Fin n → ι, cont g = m := by
  obtain ⟨⟨l⟩, hs⟩ := m
  have hl : l.length = n := by simpa using hs
  subst hl
  refine ⟨l.get, ?_⟩
  apply Subtype.ext
  simp [cont, Fin.univ_val_map]

theorem toSym_single_aux {kk ι MM : Type} [CommRing kk] [AddCommGroup MM] [Module kk MM]
    [Fintype ι] [DecidableEq ι] {n : ℕ} (g : Fin n → ι) (u : MM) :
    toSym kk (Pi.single g u : (Fin n → ι) → MM) = Pi.single (cont g) u := by
  funext m
  simp only [toSym, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply]
  by_cases h : cont g = m
  · subst h; rw [Finset.sum_eq_single g]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro hg; simp at hg
  · rw [Finset.sum_eq_zero]
    · simp [Pi.single_apply, Ne.symm h]
    · intro b hb; simp at hb; have : b ≠ g := by rintro rfl; exact h hb
      simp [Pi.single_apply, this]

theorem act_single_aux (h3 : MuEquivariant) (h4 : WordSpec) {kk VV PP RR : Type} [Field kk] [CharZero kk]
    [AddCommGroup VV] [Module kk VV] [DecidableEq PP] [DecidableEq RR] [Fintype PP] [Fintype RR]
    (S : HidaSetting kk VV PP RR) (n : ℕ) (m : Sym (RR × PP) n) (u : S.W) :
    S.act n (Pi.single m u) = S.Fs m (u : VV) := by
  obtain ⟨g, rfl⟩ := cont_surj_aux m
  rw [← toSym_single_aux (kk := kk) g u, symmetric_action_eq_symMap h3, symMap_single_eq_wordProduct,
    (h4 kk VV PP RR S n g).1]
theorem solution (h3 : MuEquivariant) (h4 : WordSpec) : ActLattice := by
  intro O K V P R _ _ _ _ _ _ _ _ _ _ _ _ S n DelL y hy
  have hy' : y = ∑ m, Pi.single m (y m) := (Finset.univ_sum_single y).symm
  have hlin : ∀ (s : Finset (Sym (R × P) n)) (f : Sym (R × P) n → Sym (R × P) n → S.W),
      S.act n (∑ m ∈ s, f m) = ∑ m ∈ s, S.act n (f m) := by
    intro s f; simp [HidaSetting.act, map_sum, Finset.smul_sum]
  rw [hy', hlin]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [act_single_aux h3 h4]
  have hm : (mfact m : K) ≠ 0 := by
    have : mfact m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
    exact_mod_cast this
  have he : S.Fs m ((y m : S.W) : V) = (mfact m) • (((mfact m : K)⁻¹) • S.Fs m ((y m : S.W) : V)) := by
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, mul_inv_cancel₀ hm, one_smul]
  rw [he]
  have hg : ((mfact m : K)⁻¹) • S.Fs m ((y m : S.W) : V) ∈ S.DeltaN n DelL :=
    Submodule.subset_span ⟨m, y m, hy m, rfl⟩
  exact (S.DeltaN n DelL).toAddSubmonoid.nsmul_mem hg _

