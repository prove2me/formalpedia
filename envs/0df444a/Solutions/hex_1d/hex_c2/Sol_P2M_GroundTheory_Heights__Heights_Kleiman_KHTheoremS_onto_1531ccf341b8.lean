-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_onto_1531ccf341b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:44:20.857987+00:00
-- url     : https://prove2.me/submissions/63c88fe6-0ec3-4bd8-9964-1910d22d0f37

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_39.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremS
import Theorems.hex_e9.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_add_nonneg_of_le_d79ce41382ec
import Theorems.hex_7f.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_finVanAt_all_264e38535b76
import Theorems.hex_39.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_cechMap_mem_cechZc_724219545959
import Theorems.hex_fc.hex_83.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_const_mem_cechZc_8bc8f9a127ff
import Theorems.hex_5c.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_devissage_fcbba29e6e8f
import Theorems.hex_3e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_exists_mem_of_surjective_8f7039c32edb
import Theorems.hex_d6.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_idealSub_finite_e5a20a2262b9
import Theorems.hex_d9.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_lmap_mk_06922a78fda8
import Theorems.hex_61.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_quotSES_87cc48739347


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
theorem _root_.solution (hFree : KH.TheoremSFreeStatement) (hSES : KH.CechSESStatement)
    (hPF : KH.PrimeFiltStatement) (hS : IsNoetherianRing S)
    (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
    (𝓜 : (K → ℤ) → Submodule S M) (hfin : Module.Finite (MRingOver S ι) M) (hgr : KH.IsMGraded S ι 𝓜) :
    ∃ c₀ : ℤ, ∀ c : K → ℤ, (∀ k, c₀ ≤ c k) → ∀ z ∈ KH.cechZc ι 𝓜 c 0,
      ∃ m ∈ 𝓜 c, ∀ I, z I = LocalizedModule.mk m 1 := by
  refine devissage hPF hS (fun (N : Type) [AddCommGroup N] [Module (MRingOver S ι) N] [Module S N] [IsScalarTower S (MRingOver S ι) N] (𝓝 : (K → ℤ) → Submodule S N) => ∃ c₀ : ℤ, ∀ c : K → ℤ, (∀ k, c₀ ≤ c k) →
    ∀ z ∈ KH.cechZc ι 𝓝 c 0, ∃ m ∈ 𝓝 c, ∀ I, z I = LocalizedModule.mk m 1)
    ⟨0, fun _ _ z _ => ⟨0, Submodule.zero_mem _, fun _ => Subsingleton.elim (α := LocalizedModule _ PUnit) _ _⟩⟩
    ?_ ?_ M 𝓜 hfin hgr
  · intro M' _ _ _ _ M _ _ _ _ M'' _ _ _ _ 𝓜' 𝓜 𝓜'' g h hg' hg hg'' hgg hhg hinj hsurj hex ⟨a, ha⟩ ⟨b, hb⟩
    have hs := hSES S K ι M' M M'' 𝓜' 𝓜 𝓜'' g h hg' hg hg'' hgg hhg hinj hsurj hex
    refine ⟨max a b, fun c hc z hz => ?_⟩
    obtain ⟨m'', hm'', hz''⟩ := hb c (fun k => le_of_max_le_right (hc k)) _ (cechMap_mem_cechZc hhg hz)
    obtain ⟨m, hm, rfl⟩ := exists_mem_of_surjective hg hg'' hhg hsurj hm''
    have hw : z - (fun _ => LocalizedModule.mk m 1) ∈ KH.cechZc ι 𝓜 c 0 := sub_mem hz (const_mem_cechZc hm)
    have hw0 : KH.cechMap S ι h 0 (z - fun _ => LocalizedModule.mk m 1) = 0 := by
      funext I
      rw [map_sub, Pi.sub_apply, hz'' I]
      show LocalizedModule.mk (h m) 1 - lmap (KH.cellMon S I.1) h (LocalizedModule.mk m 1) = 0
      rw [lmap_mk, sub_self]
    obtain ⟨z', hz', hgz'⟩ := (hs c 0).2.2.2.2.2 _ hw hw0
    obtain ⟨m', hm', hz'I⟩ := ha c (fun k => le_of_max_le_left (hc k)) z' hz'
    refine ⟨g m' + m, add_mem (hgg c m' hm') hm, fun I => ?_⟩
    have e1 : z I - LocalizedModule.mk m 1 = LocalizedModule.mk (g m') 1 := by
      have := congrFun hgz' I
      rw [Pi.sub_apply] at this
      rw [← this]
      show lmap (KH.cellMon S I.1) g (z' I) = _
      rw [hz'I I, lmap_mk]
    calc z I = (z I - LocalizedModule.mk m 1) + LocalizedModule.mk m 1 := (sub_add_cancel _ _).symm
      _ = LocalizedModule.mk (g m') 1 + LocalizedModule.mk m 1 := by rw [e1]
      _ = LocalizedModule.mk (g m' + m) 1 := by rw [LocalizedModule.mk_add_mk, one_smul, one_smul, mul_one]
  · intro 𝔭 _ hhom e
    obtain ⟨hgN, hgF, hgQ, hgi, hgq, hinj, hsurj, hex⟩ := quotSES 𝔭 hhom e
    have hs := hSES S K ι (idealSub 𝔭) (MRingOver S ι ⧸ (⊥ : Ideal (MRingOver S ι))) (MRingOver S ι ⧸ 𝔭)
      _ (fun d => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (d + e)) (fun d => KH.quotPart S 𝔭 (d + e))
      (idealSub 𝔭).subtype (quotMap 𝔭) hgN hgF hgQ hgi hgq hinj hsurj hex
    obtain ⟨c₁, h₁⟩ := (finVanAt_all hFree hSES hPF hS 1 (idealSub 𝔭) _ (idealSub_finite hS 𝔭) hgN).2 le_rfl
    refine ⟨max c₁ (∑ l, |e l|), fun c hc z hz => ?_⟩
    obtain ⟨zF, hzF, rfl⟩ := (hs c 0).2.2.2.2.1 (h₁ c fun k => le_of_max_le_left (hc k)) z hz
    obtain ⟨f, hf, hfI⟩ := (hFree S K ι e).2.2 c (add_nonneg_of_le e c fun k => le_of_max_le_right (hc k)) zF hzF
    exact ⟨quotMap 𝔭 f, hgq c f hf, fun I => by
      show lmap (KH.cellMon S I.1) (quotMap 𝔭) (zF I) = _
      rw [hfI I, lmap_mk]⟩
end GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
