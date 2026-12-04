-- Prove2me | solution 1 for PositivityTheory.Sph.sum_eq_cosT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:08:16.205703+00:00
-- url     : https://prove2.me/submissions/30a05b15-da48-49e3-99e7-cd7d7297efad

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Theorems.hex_2c.hex_bd.Thm_PositivityTheory_Sph_mem_map_conj
import Theorems.hex_db.hex_e1.Thm_PositivityTheory_Sph_mk_mul_mem
import Theorems.hex_b1.hex_a4.Thm_PositivityTheory_Sph_out_cosT
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {G : Type} [Group G]
namespace PositivityTheory.Sph
theorem _root_.solution {U K P : Subgroup G} (hKU : K ≤ U) (hPU : P ≤ U) (hIw : ∀ g ∈ U, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    {h : G} (hh : h ∈ U) (hfin : (conjInf K h).relIndex K ≠ 0) {φ : G → ℂ} (hr : ∀ g ∈ U, ∀ k ∈ K, φ (g * k) = φ g) :
    (cosT P K h).Finite ∧
      ∑ᶠ q : K ⧸ (conjInf K h).subgroupOf K, φ (((Quotient.out q : K) : G) * h) = ∑ᶠ d ∈ cosT P K h, φ (Quotient.out d) := by
  classical
  have hKPK : P ⊓ K ≤ K := inf_le_right
  let μ : K ⧸ (conjInf K h).subgroupOf K → G ⧸ K := fun q => ((((Quotient.out q : K) : G) * h : G) : G ⧸ K)
  let ι : G ⧸ (P ⊓ K) → G ⧸ K := Subgroup.quotientMapOfLE hKPK
  have hι : ∀ x : G, ι (x : G ⧸ (P ⊓ K)) = (x : G ⧸ K) := fun x => Subgroup.quotientMapOfLE_apply_mk hKPK x
  have hμ : Function.Injective μ := fun q q' e => by
    have e' := QuotientGroup.eq.1 e
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ⟨((Quotient.out q)⁻¹ * Quotient.out q').2, mem_map_conj.2 ?_⟩)
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    convert e' using 1
    group
  have hrange : Set.range μ = ι '' cosT P K h := by
    ext c
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨p, hp, k, hk, e⟩ := hIw _ (U.mul_mem (hKU (Quotient.out q).2) hh)
      refine ⟨(p : G ⧸ (P ⊓ K)), ⟨p, hp, ⟨_, (Quotient.out q).2, k⁻¹, K.inv_mem hk, by rw [e, mul_inv_cancel_right]⟩, rfl⟩, ?_⟩
      rw [hι]
      change _ = ((((Quotient.out q : K) : G) * h : G) : G ⧸ K)
      rw [e, mk_mul_mem _ hk]
    · rintro ⟨_, ⟨p, hp, ⟨a, ha, b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨((⟨a, ha⟩ : K) : K ⧸ (conjInf K h).subgroupOf K), ?_⟩
      obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul ((conjInf K h).subgroupOf K) (⟨a, ha⟩ : K)
      have hm' : ((m : K) : G) ∈ K.map (MulAut.conj h).toMonoidHom := (Subgroup.mem_subgroupOf.1 m.2).2
      rw [mem_map_conj] at hm'
      have key : ((Quotient.out ((⟨a, ha⟩ : K) : K ⧸ (conjInf K h).subgroupOf K) : K) : G) = a * ((m : K) : G) := by
        rw [hm]; rfl
      rw [hι]
      change ((((Quotient.out ((⟨a, ha⟩ : K) : K ⧸ (conjInf K h).subgroupOf K) : K) : G) * h : G) : G ⧸ K) = _
      rw [key, show a * ((m : K) : G) * h = a * h * (h⁻¹ * ((m : K) : G) * h) by group, mk_mul_mem _ hm', mk_mul_mem _ hb]
  have hinj : Set.InjOn ι (cosT P K h) := by
    rintro _ ⟨p, hp, -, rfl⟩ _ ⟨p', hp', -, rfl⟩ e
    rw [hι, hι] at e
    exact QuotientGroup.eq.2 ⟨P.mul_mem (P.inv_mem hp) hp', QuotientGroup.eq.1 e⟩
  have hfinT : (cosT P K h).Finite := by
    have : Finite (K ⧸ (conjInf K h).subgroupOf K) := Subgroup.index_ne_zero_iff_finite.1 hfin
    exact Set.Finite.of_finite_image (hrange ▸ Set.finite_range μ) hinj
  refine ⟨hfinT, ?_⟩
  have e1 : ∀ q, φ (((Quotient.out q : K) : G) * h) = φ (Quotient.out (μ q)) := fun q => by
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul K (((Quotient.out q : K) : G) * h)
    change _ = φ (Quotient.out ((((Quotient.out q : K) : G) * h : G) : G ⧸ K))
    rw [hm, hr _ (U.mul_mem (hKU (Quotient.out q).2) hh) _ m.2]
  have e2 : ∀ d ∈ cosT P K h, φ (Quotient.out (ι d)) = φ (Quotient.out d) := fun d hd => by
    have hιd : ι d = ((Quotient.out d : G) : G ⧸ K) := by
      rw [← hι]
      congr 1
      exact (QuotientGroup.out_eq' d).symm
    rw [hιd]
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul K (Quotient.out d)
    rw [hm, hr _ (hPU (out_cosT hd).1) _ m.2]
  calc ∑ᶠ q, φ (((Quotient.out q : K) : G) * h) = ∑ᶠ q, φ (Quotient.out (μ q)) := finsum_congr e1
    _ = ∑ᶠ c ∈ Set.range μ, φ (Quotient.out c) := (finsum_mem_range hμ (f := fun c => φ (Quotient.out c))).symm
    _ = ∑ᶠ c ∈ ι '' cosT P K h, φ (Quotient.out c) := by rw [hrange]
    _ = ∑ᶠ d ∈ cosT P K h, φ (Quotient.out (ι d)) := finsum_mem_image hinj
    _ = ∑ᶠ d ∈ cosT P K h, φ (Quotient.out d) := finsum_mem_congr rfl e2
end PositivityTheory.Sph
