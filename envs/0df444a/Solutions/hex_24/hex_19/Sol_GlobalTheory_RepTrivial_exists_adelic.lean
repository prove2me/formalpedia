-- Prove2me | solution 1 for GlobalTheory.RepTrivial.exists_adelic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:34:12.69554+00:00
-- url     : https://prove2.me/submissions/2e207e17-4d59-4e69-a510-7d29a2755b4d

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_ca.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftHermitianIsometryModLevelSelfDualStatement
import Definitions.hex_6a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryGroupWeakApproximationAtPrimesStatement
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionFractionalIdealDivisibleEqZero
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulMemOfMemSpan
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjectiveOfFg
import Theorems.hex_a8.hex_95.Thm_GlobalTheory_AdLat_cap_fv_add
import Theorems.hex_59.hex_fd.Thm_GlobalTheory_AdLat_cap_fv_mem
import Theorems.hex_4c.hex_43.Thm_GlobalTheory_AdLat_cap_fv_nsmul
import Theorems.hex_e3.hex_f9.Thm_GlobalTheory_AdLat_exists_adelic_matrix_of_tower
import Theorems.hex_d2.hex_1b.Thm_GlobalTheory_RepTrivial_exists_tower
import Theorems.hex_46.hex_8f.Thm_GlobalTheory_RepTrivial_inc_apply
import Theorems.hex_5c.hex_2a.Thm_GlobalTheory_RepTrivial_inc_surjective
import Theorems.hex_fd.hex_c4.Thm_GlobalTheory_RepTrivial_iso_mod
import Theorems.hex_97.hex_40.Thm_GlobalTheory_RepTrivial_red_eq_iff
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_RepTrivial_std_fg
import Theorems.hex_33.hex_79.Thm_GlobalTheory_RepTrivial_std_span
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_RepTrivial_sum_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
open NumberField IsDedekindDomain GlobalTheory.AdLat Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped TensorProduct Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.RepTrivial
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]
theorem solution (hur : Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E)) (Λ : GenLat E n)
    (hU : Λ.Unimod) {m : ℕ} (hm : 0 < m) (io : Λ.La →ₗ[𝓞 E] StdMod E n m) (hio : IsIsomMod Λ m io) :
    ∃ g : GL (Fin n) (RA (maximalRealSubfield E) E),
      g.1.mulVec '' (hat (maximalRealSubfield E) (Λ.La : Set (Fin n → E))) =
        hat (maximalRealSubfield E) (stdLat E n : Set (Fin n → E)) ∧
      GlobalTheory.UnRep.IsUnA (IsCMField.complexConj E) (1 : Matrix (Fin n) (Fin n) E) g.1 ∧
      ∀ (v : Λ.La) (x : Fin n → 𝓞 E), io v = red E n m x →
        ∃ w ∈ hat (maximalRealSubfield E) (stdLat E n : Set (Fin n → E)),
          g.1 *ᵥ fv (maximalRealSubfield E) (v : Fin n → E) =
            fv (maximalRealSubfield E) (fun j => (x j : E)) + m • w := by
  obtain ⟨f, h0, hiso, hcomp⟩ := exists_tower hur Λ hU hm io hio
  obtain ⟨hfg, hsp⟩ := GlobalTheory.GenusLatCompare.isLat_of_unimod Λ hU
  have hfac : ∀ N : ℕ, 0 < N → ∃ k, m * N.factorial = N * k := fun N hN =>
    Dvd.dvd.mul_left (Nat.dvd_factorial hN le_rfl) m
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_adelic_matrix_of_tower (maximalRealSubfield E) E n Λ.La (stdLat E n)
    (fun N => inc E n ∘ₗ f N) hfg hsp std_fg std_span
    (fun N k hN hk a => by
      obtain ⟨z, hz⟩ := hcomp N (N * k) (Nat.le_mul_of_pos_right N hk) a
      obtain ⟨c, hc⟩ := hfac N hN
      refine ⟨inc E n (c • z), ?_⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, hc, map_add, mul_smul, map_nsmul])
    (fun N hN => by
      obtain ⟨c, hc⟩ := hfac N hN
      have := hiso N
      rw [hc] at this
      exact iso_mod Λ _ this)
  refine ⟨g, hg1, hg3 (IsCMField.complexConj E) 1 1 (fun x hx y hy => ?_) fun N hN x y => ?_, fun v x hx => ?_⟩
  · obtain ⟨x, hx'⟩ := inc_surjective ⟨x, hx⟩
    obtain ⟨y, hy'⟩ := inc_surjective ⟨y, hy⟩
    cases hx'
    cases hy'
    rw [sum_one, FractionalIdeal.mem_one_iff]
    refine ⟨∑ a, x a * IsCMField.ringOfIntegersComplexConj E (y a), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, ← IsCMField.coe_ringOfIntegersComplexConj]
  · obtain ⟨c, hc⟩ := hfac N hN
    obtain ⟨b, hb⟩ := (hiso N).2.2 x y (f N x) (f N y) (fun _ => rfl) fun _ => rfl
    refine ⟨((-(c * b) : 𝓞 E) : E), (FractionalIdeal.mem_one_iff _).2 ⟨_, rfl⟩, ?_⟩
    rw [sum_one, sum_one, nsmul_eq_mul]
    rw [hc] at hb
    simp only [LinearMap.comp_apply, inc_apply]
    push_cast at hb ⊢
    linear_combination -hb
  · obtain ⟨w, hw, e⟩ := hg2 m hm v
    obtain ⟨z, hz⟩ := hcomp 0 m (Nat.zero_le m) v
    obtain ⟨z', hz'⟩ := (red_eq_iff m (f 0 v) x).1 (by rw [← hx, ← h0]; rfl)
    refine ⟨fv _ (inc E n (z' + z) : Fin n → E) + w, add_mem (cap_fv_mem _ _ _ (inc E n _).2) hw, ?_⟩
    have e1 : f m v = x + m • (z' + z) := by
      rw [hz, hz', smul_add, add_assoc]
      simp
    rw [e, LinearMap.comp_apply, e1, map_add, map_nsmul, Submodule.coe_add, AddSubmonoidClass.coe_nsmul,
      cap_fv_add, cap_fv_nsmul, smul_add, add_assoc]
    rfl
