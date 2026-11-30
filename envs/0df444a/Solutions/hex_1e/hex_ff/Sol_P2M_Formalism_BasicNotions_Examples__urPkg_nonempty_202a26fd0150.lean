-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__urPkg_nonempty_202a26fd0150
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:44:21.247822+00:00
-- url     : https://prove2.me/submissions/37f5d73c-65a7-405c-bfaf-297fcd08de35

import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
import Theorems.hex_81.hex_eb.Thm_P2M_Formalism_BasicNotions_Examples__Ur_closed_of_max_46c6a8870bed
import Theorems.hex_02.hex_a7.Thm_P2M_Formalism_BasicNotions_Examples__Ur_exists_max_6d391951872d
import Theorems.hex_ba.hex_ca.Thm_P2M_Formalism_BasicNotions_Examples__Ur_ext_gen_201822869e22
import Theorems.hex_c6.hex_f2.Thm_P2M_Formalism_BasicNotions_Examples__Ur_ext_inj_7513d5448d13
import Theorems.hex_ab.hex_1b.Thm_P2M_Formalism_BasicNotions_Examples__Ur_ext_spec_f408bcdd6fc4
import Theorems.hex_0f.hex_68.Thm_P2M_Formalism_BasicNotions_Examples__Ur_iC_int_20e4d913da1f
import Theorems.hex_63.hex_cb.Thm_P2M_Formalism_BasicNotions_Examples__Ur_isAdic_eeae974d2976
import Theorems.hex_c6.hex_56.Thm_P2M_Formalism_BasicNotions_Examples__Ur_isComplete_6753c92384f1
import Theorems.hex_45.hex_80.Thm_P2M_Formalism_BasicNotions_Examples__Ur_isDVR_c36b3450d5fc
import Theorems.hex_e3.hex_c6.Thm_P2M_Formalism_BasicNotions_Examples__Ur_mem_max_50fcbf5845d8
import Theorems.hex_f2.hex_17.Thm_P2M_Formalism_BasicNotions_Examples__Ur_res_algClosed_76a7e1e51684


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Ur IsLocalRing
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (l : ℕ) [hl : Fact l.Prime] (O0 : Type) [CommRing O0] [IsDomain O0]
    [IsDiscreteValuationRing O0] (j : O0 →+* ℂ_[l]) (hj : Function.Injective j) (hle : ∀ x, ‖j x‖ ≤ 1)
    (hlt : ∀ x ∈ maximalIdeal O0, ‖j x‖ < 1) : Nonempty (UrPkg l O0) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O0
  have h0 : j ϖ ≠ 0 := (map_ne_zero_iff j hj).mpr hϖ.ne_zero
  have h1 : ‖j ϖ‖ < 1 := hlt ϖ hϖ.not_isUnit
  have hu : ∀ u : O0ˣ, ‖j u‖ = 1 := fun u => le_antisymm (hle _) (by
    have h : ‖j u‖ * ‖j (u⁻¹ : O0ˣ)‖ = 1 := by rw [← norm_mul, ← map_mul, u.mul_inv, map_one, norm_one]
    nlinarith [hle (u⁻¹ : O0ˣ), norm_nonneg (j u), norm_nonneg (j (u⁻¹ : O0ˣ))])
  have hn : ∀ a : O0, a ≠ 0 → ∃ n : ℕ, ‖j a‖ = ‖j ϖ‖ ^ n := fun a ha => by
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    exact ⟨n, by rw [map_mul, norm_mul, hu, one_mul, map_pow, norm_pow]⟩
  let J : FractionRing O0 →+* ℂ_[l] := IsFractionRing.lift hj
  have hJ : ∀ a, J (algebraMap _ _ a) = j a := IsFractionRing.lift_algebraMap hj
  have hL : Disc J.fieldRange (j ϖ) := by
    rintro _ ⟨x, rfl⟩ hx
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O0) x
    rw [map_div₀, hJ, hJ] at hx ⊢
    obtain ⟨n, hn1⟩ := hn a (by rintro rfl; simp at hx)
    obtain ⟨m, hm⟩ := hn b (nonZeroDivisors.ne_zero hb)
    exact ⟨n - m, by rw [norm_div, hn1, hm, zpow_sub₀ (norm_ne_zero_iff.mpr h0), zpow_natCast, zpow_natCast]⟩
  obtain ⟨M, hLM, hM⟩ := exists_max _ _ hL
  have hmem : ∀ a, j a ∈ M := fun a => hLM ⟨_, hJ a⟩
  have hc := closed_of_max hM
  have := isDVR (hmem ϖ) h0 h1 hM.1
  let _ : Algebra O0 (ball M) := (j.codRestrict (ball M) fun a => (show j a ∈ ball M from And.intro (hmem a) (hle a))).toAlgebra
  have hζ : ∀ k : ℕ, ∃ ζ : ℂ_[l], IsPrimitiveRoot ζ (l ^ k) := fun k =>
    haveI : NeZero (l ^ k) := ⟨pow_ne_zero k hl.out.ne_zero⟩
    HasEnoughRootsOfUnity.exists_primitiveRoot _ _
  choose ζ hζ using hζ
  have hpos : ∀ k, 0 < l ^ k := fun k => pow_pos hl.out.pos k
  have hint : ∀ k, IsIntegral M (ζ k) := fun k =>
    ⟨Polynomial.X ^ (l ^ k) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C _ (hpos k).ne', by
      simp [(hζ k).pow_eq_one]⟩
  have hnorm : ∀ k, ‖ζ k‖ = 1 := fun k =>
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (hpos k).ne').mp (by rw [← norm_pow, (hζ k).pow_eq_one, norm_one])
  let z : ∀ k, ball (ext M (ζ k)) := fun k =>
    ⟨ζ k, IntermediateField.mem_adjoin_simple_self M (ζ k), (hnorm k).le⟩
  have hz : ∀ k, IsUnit (z k) := fun k => (Ur.isUnit_iff _ _).mpr (hnorm k)
  have hext := fun k => ext_spec (hπ := hmem ϖ) (h0 := h0) (h1 := h1) (hD := hM.1) (ζ := ζ k) hc (hint k)
  exact ⟨{ O := ball M
           O_inj := fun a b h => hj (congrArg (fun t : ball M => (t : ℂ_[l])) h)
           O_l := (mem_max M _).mpr (by
             rw [SubringClass.coe_natCast, ← map_natCast (algebraMap ℚ_[l] ℂ_[l])]
             exact (norm_algebraMap' ℂ_[l] (l : ℚ_[l])).trans_lt Padic.norm_p_lt_one)
           O_adic := isAdic (hmem ϖ) h0 h1 hM.1
           resO_ac := res_algClosed hM
           O_complete := isComplete (hmem ϖ) h0 h1 hM.1 hc
           Ok := fun k => ball (ext M (ζ k))
           dvrOk := fun k => (hext k).2
           Ok_inj := fun k => ext_inj M (ζ k)
           Ok_fin := fun k => (hext k).1
           zk := fun k => (hz k).unit
           zk_prim := fun k => IsPrimitiveRoot.of_map_of_injective (f := (ball (ext M (ζ k))).subtype)
             (hζ k) Subtype.val_injective
           Ok_gen := fun k => ext_gen (ζ := ζ k) (hint k) (z k) rfl
           iC := Ur.iC M
           iC_int := Ur.iC_int M }⟩
end Formalism.BasicNotions.Examples₂
