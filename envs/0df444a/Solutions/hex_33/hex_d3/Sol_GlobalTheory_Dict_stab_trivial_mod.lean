-- Prove2me | solution 1 for GlobalTheory.Dict.stab_trivial_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:17:48.371816+00:00
-- url     : https://prove2.me/submissions/a346e737-bf1a-4b86-a278-429935b7c931

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_e9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetFrameNeZero
import Theorems.hex_2d.hex_a4.Thm_GlobalTheory_Dict_Stab_cong_frame
import Theorems.hex_14.hex_6d.Thm_GlobalTheory_Dict_Stab_sub_mem_smul
import Theorems.hex_81.hex_97.Thm_GlobalTheory_Dict_Stab_lin_eq_add
import Theorems.hex_1d.hex_ed.Thm_GlobalTheory_Dict_Stab_quo_mem
import Theorems.hex_2e.hex_b6.Thm_GlobalTheory_Dict_Stab_det_red
import Theorems.hex_74.hex_93.Thm_GlobalTheory_CongruenceDet_det_eq_one
import Theorems.hex_c6.hex_0f.Thm_GlobalTheory_SW_Lev_bar_bar
import Theorems.hex_73.hex_b0.Thm_GlobalTheory_SW_Lev_lin_inv
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_SW_Lev_mem_conjI
import Theorems.hex_db.hex_14.Thm_GlobalTheory_SW_Lev_mem_grp
import Theorems.hex_84.hex_46.Thm_GlobalTheory_SW_Lev_mem_mapL
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
import Theorems.hex_43.hex_75.Thm_GlobalTheory_SW_Lev_span_lats
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (D : SW.Level X) (𝔐 : Ideal (𝓞 E)) (M : ℕ), D.𝔪 ≤ 𝔐 → 𝔐 * conjI 𝔐 = Ideal.span {(M : 𝓞 E)} → (∀ k ∈ D.J, ∀ i j, ∃ a ∈ 𝔐, ((k : GL (Fin r) (𝓞 E ⧸ D.𝔪)) : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j - (1 : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j = Ideal.Quotient.mk D.𝔪 a) → ∀ ga ∈ D.grp, (∀ i, Cong X 𝔐 ((ga : Matrix (Fin r) (Fin r) E) *ᵥ D.β i) (D.β i)) ∧ ∀ L ∈ D.lats, mapL ga L = L → (∀ u ∈ L, ∃ u' ∈ L, (ga : Matrix (Fin r) (Fin r) E) *ᵥ u = u + M • u') ∧ (∀ u ∈ D.sh L, ∃ u' ∈ D.sh L, (ga : Matrix (Fin r) (Fin r) E) *ᵥ u = u + M • u') ∧ ∀ k : D.J, D.Red (fun i => (ga : Matrix (Fin r) (Fin r) E) *ᵥ D.β i) k → 3 ≤ M → ((k : GL (Fin r) (𝓞 E ⧸ D.𝔪)) : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)).det = 1 := by
  intro E _ _ _ r X g bas _ n _ _ D 𝔐 M hle hn hJ ga hga
  have hM : M ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.ne_bot
    have hb : Lev.bar a ∈ conjI 𝔐 := Lev.mem_conjI.2 (by rw [Lev.bar_bar]; exact hle ha)
    have := Ideal.mul_mem_mul (hle ha) hb
    rw [hn, Nat.cast_zero, Ideal.span_singleton_zero, Ideal.mem_bot] at this
    rcases mul_eq_zero.1 this with h | h
    · exact ha0 h
    · exact ha0 (by rw [← Lev.bar_bar a, h, map_zero])
  have hc : IsCoprime 𝔐 (conjI 𝔐) := by
    obtain ⟨m, hm, m', hm', e⟩ := Ideal.isCoprime_iff_exists.1 D.cop
    exact Ideal.isCoprime_iff_exists.2 ⟨m, hle hm, m', Lev.mem_conjI.2 (hle (Lev.mem_conjI.1 hm')), e⟩
  refine ⟨Stab.cong_frame hle hJ hga, fun L hL hfix => ?_⟩
  have hu := ((Lev.mem_grp ga).1 hga).1
  have f1 : ∀ u ∈ L, Lev.lin ga u ∈ L := fun u hu => hfix ▸ ⟨u, hfix.symm ▸ hu, rfl⟩
  have f2 : ∀ u ∈ L, Lev.lin ga⁻¹ u ∈ L := fun u hu => Lev.mem_mapL.1 (hfix.symm ▸ hu)
  have hq : ∀ u ∈ L, Stab.quo ga M u ∈ L := fun u hmem =>
    Stab.quo_mem hM hn hc hL.1 hu
      (fun _ => Stab.sub_mem_smul hle (Stab.cong_frame hle hJ hga) hL f1)
      (fun _ => Stab.sub_mem_smul hle (Stab.cong_frame hle hJ (inv_mem hga)) hL f2) hmem
  have h1 : ∀ u ∈ L, ∃ u' ∈ L, (ga : Matrix (Fin r) (Fin r) E) *ᵥ u = u + M • u' :=
    fun u hmem => ⟨_, hq u hmem, Stab.lin_eq_add hM ga u⟩
  refine ⟨h1, fun u hmem => ⟨Stab.quo ga M u, fun b hb => ?_, Stab.lin_eq_add hM ga u⟩,
    fun k hk h3 => Stab.det_red hk ?_⟩
  · rw [← map_smul, ← one_smul (𝓞 E) (Stab.quo ga M _)]
    exact Lev.smul_map_mem _ (fun v hv => by rw [one_smul]; exact hq v hv) (hmem b hb)
  · refine GlobalTheory.CongruenceDet.det_eq_one E r M X.Gm L ga X.Gm_det hL.1.1 (Lev.span_lats hL) h3
      ⟨hu, fun x => ⟨f1 x, fun hx => ?_⟩⟩ h1
    exact Lev.lin_inv ga x ▸ f2 _ hx
end GlobalTheory.Dict
