-- Prove2me | solution 1 for UpperTheory.V.Pa.pair_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:06:52.615308+00:00
-- url     : https://prove2.me/submissions/d36bbd06-6f83-495e-9cda-035f3e9caaca

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_71.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlChBar
import Definitions.hex_f3.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_GdetDesc
import Definitions.hex_ea.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_ComapLam
import Definitions.hex_d8.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapStar
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DClosed
import Definitions.hex_49.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DChKer
import Definitions.hex_dd.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DkerOfKills
import Definitions.hex_10.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDet
import Definitions.hex_3f.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DToDetCH
import Definitions.hex_b1.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PairDesc
import Theorems.hex_4b.hex_0b.Thm_P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_e2.hex_a7.Thm_UpperTheory_V_CA_d_ch_ker
import Theorems.hex_8d.hex_c4.Thm_UpperTheory_V_CA_d_closed
import Theorems.hex_ec.hex_83.Thm_UpperTheory_V_CA_d_ker
import Theorems.hex_14.hex_d0.Thm_UpperTheory_V_CA_d_toDet
import Theorems.hex_06.hex_7f.Thm_UpperTheory_V_CA_d_toDet_CH
import Theorems.hex_da.hex_32.Thm_UpperTheory_V_Pa_DD_map_a
import Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Pa_DD_map_eta
import Theorems.hex_11.hex_98.Thm_UpperTheory_V_Pa_comap_lam
import Theorems.hex_a5.hex_f1.Thm_UpperTheory_V_Pa_gdet_desc
import Theorems.hex_cf.hex_ec.Thm_UpperTheory_V_Pa_map_star
import Theorems.hex_fd.hex_a2.Thm_UpperTheory_V_Pa_pl_chBar
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_07.hex_50.Thm_UpperTheory_V_W_Det_mem_ker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Pa.DD.map_a
attribute [local simp] UpperTheory.V.Pa.DD.map_ep
attribute [local simp] UpperTheory.V.Pa.DD.map_eta
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
private theorem md_single {B G G' : Type} [CommRing B] [Group G] [Group G'] (f : G →* G') (a : G) :
    MonoidAlgebra.mapDomainRingHom B f (MonoidAlgebra.single a 1) = MonoidAlgebra.single (f a) 1 := by
  simp
end

set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G' : Glob l L) (g : G.Hom G') (n : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (r : Resid G.frame O n) (r' : Resid G'.frame O n) (B : Type) [CommRing B] [Algebra O B] [IsCO O B] (u : Pair r B) (H : Subgroup G.Γ) [H.Normal], IsOpen (H : Set G.Γ) → H ≤ G.η.ker → (∀ a : G.G₀, (a : G.Γ) ∈ H → ∀ i, r.chib i a = 1) → g.p.ker = PL l H → Glob.Compat g r r' → ∃ u' : Pair r' B, u'.D.comap g.p₀ = u.D ∧ u'.ψ = u.ψ := by
  intro l _ L G G' g n O _ _ _ _ _ r r' B _ _ _ u H _ hHo hHη hHχ hker hc
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have hkill : ∀ k : G.G₀, g.p₀ k = 1 → u.D.Kills (MonoidAlgebra.single k 1 - 1) := by
    intro k hk
    have hk' : (k : G.Γ) ∈ PL l H := by
      rw [← hker, MonoidHom.mem_ker, ← g.coe_p₀, hk]; rfl
    have h1 := pl_chBar l L G n O r B u H hHo hHη hHχ ∅ k hk'
    refine UpperTheory.V.CA.d_closed u.D (maximalIdeal B) u.cont (u.D.CH ∪ ∅) ?_ _ h1
    rintro z (hz | hz)
    · refine (UpperTheory.V.CA.d_toDet u.D z).2.2.2.1 ((UpperTheory.V.CA.d_ker _ z).1.1 (UpperTheory.V.CA.d_ch_ker _ ?_))
      rw [UpperTheory.V.CA.d_toDet_CH]
      exact TwoSidedIdeal.subset_span hz
    · exact hz.elim
  obtain ⟨D', hD'⟩ := gdet_desc n B G.G₀ G'.G₀ g.p₀ u.D g.p₀_surj hkill
  obtain ⟨-, hlam, htr, hmap, -, -⟩ := comap_lam n B G.G₀ G'.G₀ g.p₀ D'
  rw [hD'] at hlam htr hmap
  obtain ⟨hstar, hoEl, -, -⟩ := map_star l L G G' g n O B
  refine ⟨{ D := D', ψ := u.ψ, cont := ?_, red := ?_, psi := ?_, P := ?_, Ord := ?_, I := ?_ }, hD', rfl⟩
  · intro i
    refine (g.adicCont_iff _ fun a => D'.lam i (MonoidAlgebra.single a 1)).1 ?_
    have : (fun a => D'.lam i (MonoidAlgebra.single (g.p₀ a) 1)) =
        fun a : G.G₀ => u.D.lam i (MonoidAlgebra.single a 1) := funext fun a => by
      rw [hlam, md_single]
    rw [this]
    exact u.cont i
  · obtain ⟨-, -, -, -, hrep, hinj⟩ := comap_lam n (ResidueField O) G.G₀ G'.G₀ g.p₀ r'.Dbar
    refine (hinj g.p₀_surj).1 _ ?_
    rw [← hmap]
    refine u.red.trans ?_
    unfold Resid.Dbar
    rw [hrep]
    congr 1
    ext a i j
    simp only [diagRep, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply, hc1]
  · intro v i
    refine ⟨(u.psi v i).cont, fun a => ?_, fun a => ?_⟩
    · rw [← hc2]; exact (u.psi v i).red a
    · rw [← hc3]; exact (u.psi v i).mu a
  · intro i a
    obtain ⟨a, rfl⟩ := g.p₀_surj a
    rw [← md_single, ← hstar, ← hlam, ← hlam]
    exact u.P i a
  · intro v a h
    obtain ⟨h, rfl⟩ := g.p₀_surj h
    rw [← md_single, ← hoEl, ← map_mul, ← htr]
    exact u.Ord v a h
  · rintro w _ ⟨⟨a, ha, rfl⟩, ha'⟩ h
    obtain ⟨h, rfl⟩ := g.p₀_surj h
    have hmem : G.φu w a ∈ r.Ip w := by
      refine ⟨⟨a, ha, rfl⟩, Subgroup.mem_iInf.2 fun i => ?_⟩
      have := Subgroup.mem_iInf.1 ha' i
      rw [MonoidHom.mem_ker] at this ⊢
      rw [hc1, MonoidHom.comp_apply, g.p₀_φu]
      exact this
    have := u.I w _ hmem h
    rw [htr, map_mul, map_sub, map_one, md_single, md_single, g.p₀_φu] at this
    exact this
end UpperTheory.V.Pa
