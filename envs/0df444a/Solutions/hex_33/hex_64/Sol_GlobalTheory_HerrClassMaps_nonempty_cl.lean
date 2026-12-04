-- Prove2me | solution 1 for GlobalTheory.HerrClassMaps.nonempty_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:12.224288+00:00
-- url     : https://prove2.me/submissions/6c80fe88-9dc0-4b58-88dc-7a0ff5394056

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixedStatement
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueCocycleStatement
import Definitions.hex_54.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinatesStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensorStatement
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Theorems.hex_0f.hex_12.Thm_GlobalTheory_HerrClassMaps_exists_class
import Theorems.hex_4f.hex_e2.Thm_GlobalTheory_HerrClassMaps_TWact_one_tmul
import Theorems.hex_7d.hex_02.Thm_GlobalTheory_HerrClassMaps_herr_eq
import Theorems.hex_f0.hex_3a.Thm_P2M_GlobalTheory_HerrClassMaps_herr__fix_dbc242fa4934
import Theorems.hex_08.hex_ac.Thm_GlobalTheory_HerrClassMaps_eu_full
import Theorems.hex_d1.hex_be.Thm_GlobalTheory_HerrClassMaps_eu_res
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HerrClassMaps
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
  [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] {RW : Type} [CommRing RW] [Algebra O RW]
  (φR : RW →ₐ[O] RW) (gR : G → (RW →ₐ[O] RW))
variable {φR gR} [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
variable {K₀ K : Type} [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s} {R : WSer Γ} {RA : Type} [CommRing RA] [Algebra O RA]
    {inclR : RA →ₐ[O] RW} {πA : RA} {I : WIo R RA RW inclR φR gR πA}
namespace GlobalTheory.HerrClassMaps
theorem _root_.solution (g1 : ∀ r, gR 1 r = r) (gmul : ∀ g h r, gR (g * h) r = gR g (gR h r))
    (gφ : ∀ g r, φR (gR g r) = gR g (φR r)) (hT : ∀ T : LocLat G Qp LL O, Setup φR gR l T)
    (hlam : (∃ lam : ↥Γ.GKs →* Multiplicative ℤ_[l], Continuous lam ∧ (∀ g, lam g = 1 ↔ Γ.resΓ (g : G) = 1) ∧
      (∀ g, lam g = Multiplicative.ofAdd 1 ↔ Γ.resΓ (g : G) = Γ.gam) ∧ (∃ g, lam g = Multiplicative.ofAdd 1) ∧
      IsClosed (Γ.GKs : Set G)) ∧ ∃ lam : G →* Multiplicative ℤ_[l], Continuous lam ∧
      (∀ g, lam g = 1 ↔ Γ.resΓ g ∈ Γ.DelF) ∧ (∀ g, Γ.resΓ g = Γ.gamK → lam g = Multiplicative.ofAdd 1))
    (E : WEt I) : Nonempty (WCl E) := by
  obtain ⟨⟨lam, lc, l1, l2, ⟨g₀, hg₀⟩, hS⟩, mu, mc, m1, m2⟩ := hlam
  obtain ⟨g₁, hg₁⟩ := Γ.resΓ_onto Γ.gamK
  have eu₁ : ∀ T (p : ↥(herrCocycles (E.γD T Γ.gam) (E.φD T))) b,
      TWmap φR T b - b = E.jD T (p : E.DD T × E.DD T).1 →
      ∃! c : ↥(latticeCocycles (resLat T Γ.GKs)), Fits (resLat T Γ.GKs) (jT RW T) (fun g => TWact (gR g) T (g : G)) lam b
        (E.jD T (p : E.DD T × E.DD T).2) c := by
    intro T p b hb
    refine eu_res g1 gmul gφ T (hT T) _ hS lam g₀ lc hg₀ b _ _ hb (fun h hh => ?_) ?_
    · rw [← E.jD_act, ← E.jD_act, (l1 h).1 hh, E.γD_one, E.γD_one]
      exact ⟨rfl, rfl⟩
    · rw [← E.jD_act, ← E.jD_φ, (l2 g₀).1 hg₀, ← map_sub, ← map_sub, herr_eq p.2]
  have eu₂ : ∀ T (p : ↥(herrZ1Δ (E.γD T Γ.gamK) (E.φD T) Γ.DelF (E.γD T))) b,
      TWmap φR T b - b = E.jD T (p : E.DD T × E.DD T).1 →
      ∃! c : ↥(latticeCocycles T.L), Fits T.L (jT RW T) (fun g => TWact (gR g) T g) mu b
        (E.jD T (p : E.DD T × E.DD T).2) c := by
    intro T p b hb
    refine eu_full g1 gmul gφ T (hT T) mu g₁ mc (m2 _ hg₁) b _ _ hb (fun h hh => ?_) ?_
    · have := herrΔ_fix p.2 ((m1 h).1 hh)
      rw [← E.jD_act, ← E.jD_act, this.1, this.2]
      exact ⟨rfl, rfl⟩
    · rw [← E.jD_act, ← E.jD_φ, hg₁, ← map_sub, ← map_sub, herr_eq p.2.1]
  have ex₁ := fun T : LocLat G Qp LL O => exists_class (resLat T Γ.GKs) (jT RW T)
    (fun g => TWact (gR g) T (g : G)) lam (TWmap φR T)
    (fun x => (T.cont x).comp continuous_subtype_val) (fun g t => TWact_one_tmul _ T (g : G) t)
    (hT T).1.1 (hT T).1.2
    ((E.jD T).comp ((LinearMap.fst O _ _).comp (herrCocycles (E.γD T Γ.gam) (E.φD T)).subtype))
    ((E.jD T).comp ((LinearMap.snd O _ _).comp (herrCocycles (E.γD T Γ.gam) (E.φD T)).subtype)) (eu₁ T)
  have ex₂ := fun T : LocLat G Qp LL O => exists_class T.L (jT RW T)
    (fun g => TWact (gR g) T g) mu (TWmap φR T)
    T.cont (fun g t => TWact_one_tmul _ T g t)
    (hT T).1.1 (hT T).1.2
    ((E.jD T).comp ((LinearMap.fst O _ _).comp (herrZ1Δ (E.γD T Γ.gamK) (E.φD T) Γ.DelF (E.γD T)).subtype))
    ((E.jD T).comp ((LinearMap.snd O _ _).comp (herrZ1Δ (E.γD T Γ.gamK) (E.φD T) Γ.DelF (E.γD T)).subtype))
    (eu₂ T)
  choose cl hcl using ex₁
  choose clK hclK using ex₂
  refine ⟨⟨cl, clK, fun hγ T pr pr' hp => ?_, fun T pr b hb => ?_, fun _ T pr b hb => ?_⟩⟩
  · obtain ⟨b, hb⟩ := (hT T).1.1 (E.jD T (pr : E.DD T × E.DD T).1)
    obtain ⟨c, hc, -⟩ := eu₂ T pr b hb
    rw [← hclK T pr b c hb hc]
    refine hcl T pr' b ⟨_, resFun_Z1T T Γ.GKs c c.2⟩ (hb.trans (congrArg (fun q => E.jD T q.1) hp.symm)) ?_
    intro g t ht
    have := hc g t ht
    refine ⟨fun h => this.1 ((m1 _).2 ?_), fun h => (this.2 (m2 _ ?_)).trans ?_⟩
    · rw [(l1 g).1 h, Γ.DelF_def]
      exact ⟨1, one_pos, one_pow _⟩
    · rw [(l2 g).1 h, hγ]
    · rw [← hp]; rfl
  · obtain ⟨c, hc, -⟩ := eu₁ T pr b hb
    exact ⟨c, hcl T pr b c hb hc, fun g t ht =>
      ⟨fun h => (hc g t ht).1 ((l1 g).2 h), fun h => (hc g t ht).2 ((l2 g).2 h)⟩⟩
  · obtain ⟨c, hc, -⟩ := eu₂ T pr b hb
    exact ⟨c, hclK T pr b c hb hc, fun g t ht =>
      ⟨fun h => (hc g t ht).1 ((m1 g).2 h), fun h => (hc g t ht).2 (m2 g h)⟩⟩
end GlobalTheory.HerrClassMaps
