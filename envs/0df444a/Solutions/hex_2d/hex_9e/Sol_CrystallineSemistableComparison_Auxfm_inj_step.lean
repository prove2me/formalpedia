-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfm.inj_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:22.379023+00:00
-- url     : https://prove2.me/submissions/ed14d38c-cee5-4082-9d02-bab0453073a4

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_86.hex_54.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DcColSurj
import Definitions.hex_7f.hex_60.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_DoubleComplexMapMemTotal
import Theorems.hex_82.hex_08.Thm_CrystallineSemistableComparison_Auxfm_surj_get
import Theorems.hex_ba.hex_b9.Thm_CrystallineSemistableComparison_Auxfm_inj_get
import Theorems.hex_c0.hex_93.Thm_CrystallineSemistableComparison_Auxfm_unsign
import Theorems.hex_d5.hex_a7.Thm_CrystallineSemistableComparison_Auxfm_sign_eq_zero
import Theorems.hex_a9.hex_a5.Thm_CrystallineSemistableComparison_Auxfm_D_Bf
import Theorems.hex_af.hex_c9.Thm_CrystallineSemistableComparison_Auxfm_Bf_le
import Theorems.hex_00.hex_ef.Thm_CrystallineSemistableComparison_Auxfm_D_at
import Theorems.hex_8d.hex_ad.Thm_CrystallineSemistableComparison_Auxfm_sgl_mem
import Theorems.hex_19.hex_dd.Thm_P2M_CrystallineSemistableComparison_Auxfm___apply_84d6cddc5078
import Theorems.hex_47.hex_7d.Thm_P2M_CrystallineSemistableComparison_Auxfm___D_7cdd2e94a48f
import Theorems.hex_7f.hex_e3.Thm_P2M_CrystallineSemistableComparison_Auxfm___sgl_33fbc1b62eea
import Theorems.hex_d9.hex_62.Thm_CrystallineSemistableComparison_Auxfm_colB
import Theorems.hex_50.hex_45.Thm_CrystallineSemistableComparison_Auxfm_D_mem_Bf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfm
variable {R : Type} [CommRing R] {K : DCx.{w} R} {L : DCx.{w'} R}
namespace CrystallineSemistableComparison.Auxfm
theorem _root_.solution (φ : DCx.Hom K L (RingHom.id R)) (s : R) (k j : ℕ)
    (hS : SurjUpTo s ((φ.col k).mapH j)) (hI : InjUpTo s ((φ.col k).mapH (j + 1)))
    (x : ∀ p q, K.X p q) (hx : x ∈ K.T (k + j + 1)) (hDx : K.D x = 0)
    (g : ∀ p q, K.X p q) (hg : g ∈ Bf K (k + j + 1)) (t : ∀ p q, L.X p q) (ht : t ∈ L.T (k + j))
    (he : Sup K k (s ^ (2 * k) • x - g)) (hΦ : Φ φ (s ^ (2 * k) • x - g) = L.D t) (htk : Sup L k t) :
    ∃ g ∈ Bf K (k + j + 1), ∃ t ∈ L.T (k + j), Sup K (k + 1) (s ^ (2 * (k + 1)) • x - g) ∧
      Φ φ (s ^ (2 * (k + 1)) • x - g) = L.D t ∧ Sup L (k + 1) t := by
  have heT : s ^ (2 * k) • x - g ∈ K.T (k + j + 1) := sub_mem (Submodule.smul_mem _ _ hx) (Bf_le K hg)
  have hDe : K.D (s ^ (2 * k) • x - g) = 0 := by rw [map_sub, map_smul, hDx, D_Bf K hg, smul_zero, sub_zero]
  set e := s ^ (2 * k) • x - g with he_def
  have hec : K.dv k (j + 1) (e k (j + 1)) = 0 := by
    have h := congrFun (congrFun hDe k) (j + 1 + 1)
    rw [D_at K he (j + 1)] at h
    exact sign_eq_zero h
  have hφe : (φ.col k).f (j + 1) (e k (j + 1)) ∈ (L.col k).B (j + 1) := by
    refine ⟨(-1 : ℤ) ^ k • t k j, ?_⟩
    have h := congrFun (congrFun hΦ k) (j + 1)
    rw [D_at L htk j, Φ_apply] at h
    change L.dv k j ((-1 : ℤ) ^ k • t k j) = φ.f k (j + 1) (e k (j + 1))
    rw [map_zsmul, h]
  obtain ⟨c, hc⟩ := inj_get (φ.col k) s (j + 1) hI _ hec hφe
  change K.dv k j c = s • e k (j + 1) at hc
  have hgm : K.D ((-1 : ℤ) ^ k • K.sgl k j c) ∈ Bf K (k + j + 1) := D_mem_Bf (zsmul_mem (sgl_mem K rfl c) _)
  have e1 : s ^ (2 * k + 1) • x - (s • g + K.D ((-1 : ℤ) ^ k • K.sgl k j c)) =
      s • e - K.D ((-1 : ℤ) ^ k • K.sgl k j c) := by
    rw [he_def, pow_succ s (2 * k), mul_smul, smul_comm (s ^ (2 * k)) s x, smul_sub]; abel
  set e' := s • e - K.D ((-1 : ℤ) ^ k • K.sgl k j c) with he'_def
  have he'k : Sup K (k + 1) e' := by
    intro p' q' hp
    rw [he'_def, map_zsmul, K.D_sgl, smul_add, unsign]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply]
    rw [K.sgl_ne _ (Or.inl (by omega)), smul_zero, zero_add]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · rw [he p' q' hp, K.sgl_ne _ (Or.inl (by omega)), smul_zero, sub_zero]
    · subst hp
      by_cases hq : q' = j + 1
      · subst hq; rw [K.sgl_self, ← hc, sub_self]
      · rw [heT _ q' (by omega), K.sgl_ne _ (Or.inr hq), smul_zero, sub_zero]
  have ht'T : s • t - (-1 : ℤ) ^ k • L.sgl k j (φ.f k j c) ∈ L.T (k + j) :=
    sub_mem (Submodule.smul_mem _ _ ht) (zsmul_mem (sgl_mem L rfl _) _)
  set t' := s • t - (-1 : ℤ) ^ k • L.sgl k j (φ.f k j c) with ht'_def
  have hΦ' : Φ φ e' = L.D t' := by
    rw [he'_def, ht'_def]
    simp only [map_sub, map_smul, map_zsmul, Φ_D, Φ_sgl, hΦ]
  have ht'k : Sup L k t' := by
    intro p' q' hp
    rw [ht'_def]; simp only [Pi.sub_apply, Pi.smul_apply]
    rw [htk p' q' hp, L.sgl_ne _ (Or.inl (by omega)), smul_zero, smul_zero, sub_zero]
  have ht'c : L.dv k j (t' k j) = 0 := by
    have h := congrFun (congrFun hΦ' k) (j + 1)
    rw [D_at L ht'k j, Φ_apply, he'k k (j + 1) (by omega), map_zero] at h
    exact sign_eq_zero h.symm
  obtain ⟨c', hc'0, hc'⟩ := surj_get (φ.col k) s j hS (t' k j) ht'c
  change K.dv k j c' = 0 at hc'0
  change φ.f k j c' - s • t' k j ∈ _ at hc'
  obtain ⟨w₀, hw₀, hw₀e⟩ := colB _ hc'
  have e2 : s ^ (2 * (k + 1)) • x - (s • (s • g + K.D ((-1 : ℤ) ^ k • K.sgl k j c)) + K.D (K.sgl k j c')) =
      s • e' - K.D (K.sgl k j c') := by
    rw [← e1, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, pow_succ s (2 * k + 1), mul_smul,
      smul_comm (s ^ (2 * k + 1)) s x, smul_sub]; abel
  refine ⟨s • (s • g + K.D ((-1 : ℤ) ^ k • K.sgl k j c)) + K.D (K.sgl k j c'),
    add_mem (Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ hg) hgm)) (D_mem_Bf (sgl_mem K rfl c')),
    s • t' - L.sgl k j (φ.f k j c') + w₀,
    add_mem (sub_mem (Submodule.smul_mem _ _ ht'T) (sgl_mem L rfl _)) (Bf_le L hw₀), ?_, ?_, ?_⟩
  · intro p' q' hp
    rw [e2, K.D_sgl, hc'0, map_zero, smul_zero, add_zero]
    simp only [Pi.sub_apply, Pi.smul_apply]
    rw [he'k p' q' hp, K.sgl_ne _ (Or.inl (by omega)), smul_zero, sub_zero]
  · rw [e2]
    simp only [map_sub, map_smul, map_add, Φ_D, Φ_sgl, hΦ', D_Bf L hw₀, add_zero]
  · intro p' q' hp
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    rw [hw₀e p' q' (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · rw [ht'k p' q' hp, L.sgl_ne _ (Or.inl (by omega)), L.sgl_ne _ (Or.inl (by omega))]; simp
    · subst hp
      by_cases hq : q' = j
      · subst hq; rw [L.sgl_self, L.sgl_self]; abel
      · rw [ht'T _ q' (by omega), L.sgl_ne _ (Or.inr hq), L.sgl_ne _ (Or.inr hq)]; simp
end CrystallineSemistableComparison.Auxfm
