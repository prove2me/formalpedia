-- Prove2me | solution 1 for UpperTheory.V.X.So.contLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:56:42.167216+00:00
-- url     : https://prove2.me/submissions/a34a2d5a-ea19-41fe-8500-581d4b10d656

import Definitions.hex_7d.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoDefs
import Definitions.hex_41.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ContTw
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_d8.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantMaps
import Definitions.hex_69.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoContLev
import Theorems.hex_56.hex_7a.Thm_UpperTheory_Reformulated_B_LocallyConstantFunctions_locConst
import Theorems.hex_58.hex_a6.Thm_UpperTheory_Reformulated_B_LocallyConstantMaps_locConst
import Theorems.hex_29.hex_ed.Thm_UpperTheory_V_Base_contTw
import Theorems.hex_70.hex_48.Thm_UpperTheory_V_Base_dvrFacts
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_fd.hex_20.Thm_UpperTheory_V_X_Lev_mk_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X
private theorem locConst {Γ A : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group A] (ψ : Γ →* A)
    (h : IsOpen (ψ.ker : Set Γ)) : IsLocallyConstant ψ :=
  _root_.UpperTheory.Reformulated.B.LocallyConstantMaps.locConst ψ h
private theorem dvd_pow_l (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (a : O) (ha : a ≠ 0) : ∃ N : ℕ, a ∣ (l : O) ^ N := by
  obtain ⟨-, -, -, -, -, h0, -, hval, -⟩ := dvrFacts l O
  rw [hval, Ne, IsDiscreteValuationRing.addVal_eq_zero_iff] at h0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨N, hN⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hϖ
  have hl : ϖ ∣ (l : O) := by
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]
    exact h0
  exact ⟨N, hN.dvd.trans (pow_dvd_pow_of_dvd hl N)⟩
private theorem locConst_smul (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (M : Type)
    [AddCommGroup M] [Module O M] (N : ℕ) (m : M) (hm : (l : O) ^ N • m = 0) :
    IsLocallyConstant fun c : ℤ_[l] => algebraMap ℤ_[l] O c • m := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro c
  have hp : (0 : ℝ) < (l : ℝ) ^ (-(N : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
  filter_upwards [Metric.closedBall_mem_nhds c hp] with x hx
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton'] at hx
  obtain ⟨t, ht⟩ := hx
  rw [← sub_eq_zero, ← sub_smul, ← map_sub, ← ht, map_mul, map_pow, map_natCast, mul_smul, hm, smul_zero]
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X
namespace UpperTheory.V.X.So
theorem _root_.solution :
    ∀ (k Ω : Type) [Field k] [NumberField k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] (ψ : G k Ω →* Oˣ) (n : ℤ), IsOpen (ψ.ker : Set (G k Ω)) → ∀ (a : O) (M : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation O (G k Ω) M), IsLev a (ψ * chiO k Ω l O ^ n) ρ → ContAction ρ := by
  intro k Ω _ _ _ _ _ l _ O _ _ _ _ _ ψ n hψ a M _ _ _ _ ρ h
  have hc := (contTw k Ω l).1
  obtain ⟨N, b, hb⟩ := dvd_pow_l l O a h.ne
  obtain ⟨e⟩ := h.cyc
  refine continuous_prod_of_discrete_right.2 fun m => ?_
  have hm : (l : O) ^ N • m = 0 := by
    apply e.injective
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e m)
    rw [map_smul, map_zero, ← hx]
    show Ideal.Quotient.mk _ ((l : O) ^ N * x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hb, mul_assoc]
    exact dvd_mul_right _ _
  have h1 := (locConst_smul l O M N m hm).comp_continuous
    (f := fun g => ((cycZ k Ω l g ^ n : ℤ_[l]ˣ) : ℤ_[l])) (Units.continuous_val.comp (hc.zpow n))
  have h2 := ((locConst ψ hψ).prodMk h1).comp fun p : Oˣ × M => (p.1 : O) • p.2
  refine h2.continuous.congr fun g => ?_
  show (ψ g : O) • (algebraMap ℤ_[l] O ((cycZ k Ω l g ^ n : ℤ_[l]ˣ) : ℤ_[l]) • m) = ρ g m
  have e' : chiO k Ω l O g ^ n = Units.map (algebraMap ℤ_[l] O).toMonoidHom (cycZ k Ω l g ^ n) :=
    (map_zpow (Units.map (algebraMap ℤ_[l] O).toMonoidHom) (cycZ k Ω l g) n).symm
  rw [h.act]
  show _ = ((ψ g * chiO k Ω l O g ^ n : Oˣ) : O) • m
  rw [Units.val_mul, mul_smul, e']
  rfl
end UpperTheory.V.X.So
