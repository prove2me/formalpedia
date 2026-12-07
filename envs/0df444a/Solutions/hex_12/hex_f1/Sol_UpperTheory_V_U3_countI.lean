-- Prove2me | solution 1 for UpperTheory.V.U3.countI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:02.579599+00:00
-- url     : https://prove2.me/submissions/014026a8-7773-4897-9284-43ff760eb822

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_03.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_GdOfHost
import Definitions.hex_aa.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbFacts
import Definitions.hex_79.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrbSum
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_80.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_primesex
import Definitions.hex_17.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_CountI
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_4e.hex_d8.Thm_KStar_Ram_HostDataOf_card
import Theorems.hex_72.hex_a6.Thm_KStar_Ram_HostData_card
import Theorems.hex_44.hex_40.Thm_UpperTheory_V_HV_Host_mem_X
import Theorems.hex_f7.hex_39.Thm_UpperTheory_V_HV_Vn_nonneg
import Theorems.hex_9c.hex_f9.Thm_UpperTheory_V_HV_gdOfHost
import Theorems.hex_18.hex_3e.Thm_UpperTheory_V_HV_hostIndex
import Theorems.hex_6d.hex_4e.Thm_UpperTheory_V_HV_kstar
import Theorems.hex_88.hex_cc.Thm_UpperTheory_V_HV_mem_orb
import Theorems.hex_1d.hex_58.Thm_UpperTheory_V_HV_orbFacts
import Theorems.hex_f7.hex_bf.Thm_UpperTheory_V_HV_orbSum
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_ce.hex_3d.Thm_UpperTheory_V_pK_pOne_prime_conditions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
private theorem absorb (A N t e : ℝ) (k a : ℕ) (hk : A ≤ 16 ^ k) (hN : 16 ≤ N) (he : 0 ≤ e) (het : e + 1 ≤ t) :
    A * N * (N * (e + 1)) ^ a ≤ (N * t) ^ (k + 1 + a) := by
  have h0 : 0 ≤ N := by linarith
  have ht : 1 ≤ t := by linarith
  have h1 : A ≤ N ^ k := hk.trans (pow_le_pow_left₀ (by norm_num) hN k)
  have h2 : N ≤ N * t := le_mul_of_one_le_right h0 ht
  calc A * N * (N * (e + 1)) ^ a ≤ N ^ k * N * (N * t) ^ a := by gcongr
    _ ≤ (N * t) ^ k * (N * t) * (N * t) ^ a := by gcongr
    _ = (N * t) ^ (k + 1 + a) := by ring
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3
namespace UpperTheory.V.U3
theorem _root_.solution :
    CorGK → CountI := by
  intro hC χ
  classical
  obtain ⟨hpK, hpK4, hpK7, hpKcop⟩ := (pK_pOne_prime_conditions χ).1
  obtain ⟨hdisc, -, -, -⟩ := kstar (pK χ) hpK hpK4
  obtain ⟨c₅, A, hcor⟩ := hC (Kstar (pK χ))
  obtain ⟨r₁, hr₁B, hr₁⟩ := Nat.exists_infinite_primes (30 * χ.N * pK χ + 1)
  obtain ⟨r₂, hr₂B, hr₂⟩ := Nat.exists_infinite_primes (r₁ + 1)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (c₅ : ℝ) * (Real.log r₁ + Real.log r₂)) (by norm_num : (1 : ℝ) < 16)
  refine ⟨k + 1 + A, r₁, r₂, hr₁, hr₂, ?_⟩
  intro h hχ h1q h1d h2q h2d t hBig e he het Ω _ _ _ c Ls hLs
  subst hχ
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  letI : Algebra (Kstar (pK h.chi)) Ω :=
    (IsAlgClosed.lift (M := Ω) (R := ℚ) (S := Kstar (pK h.chi))).toRingHom.toAlgebra
  obtain ⟨-, -, h16, -, -, hprimeN, -⟩ := hostIndex h
  have hN0 := h.N_pos
  have hqpos : 0 < h.chi.N := Nat.pos_of_ne_zero (h.chi.ne.out)
  have hnd : ∀ p : ℕ, p.Prime → 30 * h.chi.N * pK h.chi + 1 ≤ p → p < h.q1 → p < h.d →
      ¬ p ∣ 30 * h.N * (NumberField.discr (Kstar (pK h.chi))).natAbs := by
    intro p hp hpB hpq hpd hdiv
    rw [hdisc, Int.natAbs_neg, Int.natAbs_natCast] at hdiv
    have hp30 : 30 < p := by nlinarith [hpK7]
    rcases (Nat.Prime.dvd_mul hp).1 hdiv with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · have := Nat.le_of_dvd (by norm_num) h2
        omega
      · rcases (hprimeN p hp).1 h2 with h3 | h3 | h3 | h3
        · omega
        · have := Nat.le_of_dvd hqpos h3
          nlinarith [hpK7]
        · omega
        · omega
    · have := Nat.le_of_dvd (by omega) h1
      nlinarith [hqpos]
  have hnd1 := hnd r₁ hr₁ hr₁B h1q h1d
  have hnd2 := hnd r₂ hr₂ (by omega) h2q h2d
  have hne : r₁ ≠ r₂ := by omega
  set T : Finset (Subgroup (ZMod h.N)ˣ) :=
    Ls.biUnion (fun l => (h.X (c l) e).image (fun ψ => (MulChar.toUnitHom ψ).ker)) with hT
  have hcorK : ∀ K' : Subgroup (ZMod h.N)ˣ,
      (∀ l ∈ Ls.filter (fun l => ∃ ψ ∈ h.X (c l) e, (MulChar.toUnitHom ψ).ker = K'),
        ∀ ψ ∈ orb (c l) K', Vlen Ω (c l) e ψ ≠ ⊤) ∧
      ∑ l ∈ Ls.filter (fun l => ∃ ψ ∈ h.X (c l) e, (MulChar.toUnitHom ψ).ker = K'),
        Real.log ((l : ℕ) : ℝ) * ∑ ψ ∈ orb (c l) K', Vn Ω (c l) e ψ ≤
        2 * (c₅ : ℝ) * (K'.index.totient : ℝ) * ((h.N : ℝ) * ((e : ℝ) + 1)) ^ A *
          (Real.log r₁ + Real.log r₂) := by
    intro K'
    refine hcor Ω e h.N K' r₁ r₂ hr₁ hr₂ hne hnd1 hnd2 c _ ?_
    intro l hl
    obtain ⟨hlLs, ψ, hψ, hker⟩ := Finset.mem_filter.1 hl
    obtain ⟨hchar, hpar⟩ := (Host.mem_X h).1 hψ
    exact ⟨ψ, (mem_orb _).2 hker, gdOfHost h t hBig Ω l e (hLs l hlLs).1 he het (hLs l hlLs).2 _ ψ hchar hpar⟩
  have hmapT : ∀ l ∈ Ls, ∀ ψ ∈ h.X (c l) e, (MulChar.toUnitHom ψ).ker ∈ T := by
    intro l hl ψ hψ
    rw [hT, Finset.mem_biUnion]
    exact ⟨l, hl, Finset.mem_image_of_mem _ hψ⟩
  have hsumT : ∑ K' ∈ T, ((K'.index.totient : ℕ) : ℝ) ≤ (h.N : ℝ) := by
    have hcyc : ∀ K' ∈ T, IsCyclic ((ZMod h.N)ˣ ⧸ K') := by
      intro K' hK'
      rw [hT, Finset.mem_biUnion] at hK'
      obtain ⟨l, -, hK'⟩ := hK'
      obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.1 hK'
      exact (orbFacts _ h.N ψ).2.1
    have h1 := orbSum (ZMod h.N)ˣ T hcyc
    have h2 : Nat.card (ZMod h.N)ˣ ≤ h.N := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      exact Nat.totient_le _
    exact_mod_cast h1.trans h2
  have hc5 : (0 : ℝ) ≤ c₅ := by positivity
  have hL : 0 ≤ Real.log r₁ + Real.log r₂ := add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hP : 0 ≤ ((h.N : ℝ) * ((e : ℝ) + 1)) ^ A := by positivity
  have hN16 : (16 : ℝ) ≤ h.N := by exact_mod_cast Nat.le_of_dvd hN0 h16
  have het' : (e : ℝ) + 1 ≤ t := by exact_mod_cast Nat.succ_le_of_lt het
  refine ⟨?_, ?_⟩
  · intro l hl ψ hψ
    exact (hcorK _).1 l (Finset.mem_filter.2 ⟨hl, ψ, hψ, rfl⟩) ψ ((mem_orb _).2 rfl)
  · have hstep : ∀ l ∈ Ls, Real.log ((l : ℕ) : ℝ) * ∑ ψ ∈ h.X (c l) e, Vn Ω (c l) e ψ ≤
        ∑ K' ∈ T, if (∃ ψ ∈ h.X (c l) e, (MulChar.toUnitHom ψ).ker = K') then
          Real.log ((l : ℕ) : ℝ) * ∑ ψ ∈ orb (c l) K', Vn Ω (c l) e ψ else 0 := by
      intro l hl
      have hlog : 0 ≤ Real.log ((l : ℕ) : ℝ) := Real.log_natCast_nonneg _
      rw [← Finset.sum_fiberwise_of_maps_to (hmapT l hl), Finset.mul_sum]
      refine Finset.sum_le_sum fun K' _ => ?_
      split_ifs with hex
      · apply mul_le_mul_of_nonneg_left _ hlog
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro ψ hψ
          exact (mem_orb _).2 (Finset.mem_filter.1 hψ).2
        · intro ψ _ _
          exact Vn_nonneg Ω _ e ψ
      · have hempty : (h.X (c l) e).filter (fun ψ => (MulChar.toUnitHom ψ).ker = K') = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ψ hψ hk
          exact hex ⟨ψ, hψ, hk⟩
        rw [hempty, Finset.sum_empty, mul_zero]
    calc _ ≤ ∑ l ∈ Ls, ∑ K' ∈ T, (if (∃ ψ ∈ h.X (c l) e, (MulChar.toUnitHom ψ).ker = K') then
          Real.log ((l : ℕ) : ℝ) * ∑ ψ ∈ orb (c l) K', Vn Ω (c l) e ψ else 0) := Finset.sum_le_sum hstep
      _ = ∑ K' ∈ T, ∑ l ∈ Ls.filter (fun l => ∃ ψ ∈ h.X (c l) e, (MulChar.toUnitHom ψ).ker = K'),
          Real.log ((l : ℕ) : ℝ) * ∑ ψ ∈ orb (c l) K', Vn Ω (c l) e ψ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K' _ => ?_
        rw [Finset.sum_filter]
      _ ≤ ∑ K' ∈ T, 2 * (c₅ : ℝ) * (K'.index.totient : ℝ) * ((h.N : ℝ) * ((e : ℝ) + 1)) ^ A *
          (Real.log r₁ + Real.log r₂) := Finset.sum_le_sum fun K' _ => (hcorK K').2
      _ = (2 * (c₅ : ℝ) * (Real.log r₁ + Real.log r₂)) * ((h.N : ℝ) * ((e : ℝ) + 1)) ^ A *
          ∑ K' ∈ T, ((K'.index.totient : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun K' _ => by ring
      _ ≤ (2 * (c₅ : ℝ) * (Real.log r₁ + Real.log r₂)) * ((h.N : ℝ) * ((e : ℝ) + 1)) ^ A * (h.N : ℝ) :=
        mul_le_mul_of_nonneg_left hsumT (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc5) hL) hP)
      _ = (2 * (c₅ : ℝ) * (Real.log r₁ + Real.log r₂)) * (h.N : ℝ) * ((h.N : ℝ) * ((e : ℝ) + 1)) ^ A := by ring
      _ ≤ ((h.N : ℝ) * (t : ℝ)) ^ (k + 1 + A) :=
        absorb _ _ _ _ k A hk.le hN16 (Nat.cast_nonneg e) het'
end UpperTheory.V.U3
