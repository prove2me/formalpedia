-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.eqK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:58.741888+00:00
-- url     : https://prove2.me/submissions/e2f50265-4ea2-4eb7-889e-d25999c9f911

import Definitions.hex_19.hex_62.Def_Development_WeilBound_ThetaLifts_LocalTheory_UatClosure
import Definitions.hex_f2.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ISmulEqZero
import Theorems.hex_6c.hex_2c.Thm_P2M_PositivityTheory_ThKG_Loc_I_right__a7a14bc25df2
import Theorems.hex_6f.hex_39.Thm_PositivityTheory_ThKG_Loc_Side_clm
import Theorems.hex_6c.hex_82.Thm_PositivityTheory_ThKG_Loc_Side_arch
import Theorems.hex_a2.hex_f6.Thm_PositivityTheory_ThKG_Loc_exists_test_vectors
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_fa.Thm_GlobalTheory_Doubling_HasIwasawa_arch
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_b9.hex_27.Thm_PositivityTheory_ThKG_I_smul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
variable {B : Base F E} {M : Model σ X W} {om : Rep σ X W} {P : Type} [AddCommGroup P] [Module ℂ P] {Q : Pl F → Type}
  [∀ v, AddCommGroup (Q v)] [∀ v, Module ℂ (Q v)] {pi : SInf F (Fin n × Fin d) →ₗ[ℂ] P} {p : ∀ v, Fl F v n d →ₗ[ℂ] Q v}
  {S : ∀ v : Pl F, Submodule ℂ (Fl F v n d)}
variable {M₁ : Model σ X₁ W₁} {om₁ : Rep σ X₁ W₁} {P₁ : Type} [AddCommGroup P₁] [Module ℂ P₁] {Q₁ : Pl F → Type}
  [∀ v, AddCommGroup (Q₁ v)] [∀ v, Module ℂ (Q₁ v)] {pi₁ : SInf F (Fin n₁ × Fin d₁) →ₗ[ℂ] P₁} {p₁ : ∀ v, Fl F v n₁ d₁ →ₗ[ℂ] Q₁ v}
  {S₁ : ∀ v : Pl F, Submodule ℂ (Fl F v n₁ d₁)} {H' : Plane E d d₁} {χ : Chr F E} {r : ℝ} {Ev : Fn F n d → Fn F n₁ d₁}
  {L : SInf F (Fin n × Fin d) →L[ℂ] SInf F (Fin n₁ × Fin d₁)} {Λ : ∀ v : Pl F, Fl F v n d →ₗ[ℂ] Fl F v n₁ d₁}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution (s : Side B M om pi p S) (s₁ : Side B M₁ om₁ pi₁ p₁ S₁) (b : Br B M om M₁ om₁ H' χ r S S₁ Ev L Λ)
    (j : Inj B M₁ om₁ pi₁ p₁ S₁) (pt : Pt B M S pi₁ p₁ L Λ) {k k₁ t} (hk : k ∈ KInf σ W B.emb) (hk₁ : k₁ ∈ KInf σ W₁ B.emb)
    (hl : IsLevi H' t k₁ k) {f f₁ f' f₁' : SInf F _} (hf : f ∈ M.Pol B.ψ B.emb) (hf₁ : f₁ ∈ M₁.Pol B.ψ B.emb)
    (a : Acts (evI F) (om (1, k)) f f') (a₁ : Acts (evI F) (om₁ (1, k₁)) f₁ f₁') (e : pi₁ (L f) = pi₁ f₁) :
    pi₁ (L f') = sc χ r t • pi₁ f₁' := by
  obtain ⟨φ, ψ, c, hc, hφ, hψ, h1, h2⟩ := exists_test_vectors b j pt
  obtain ⟨T, hT, hT'⟩ := s.op k hk.1
  obtain ⟨T₁, hT₁, hT₁'⟩ := s₁.op k₁ hk₁.1
  obtain rfl := (s.uniq f f' (T f)).1 _ a (hT.2 f)
  have := h2 (L (T f) + (-sc χ r t) • T₁ (L f))
    (add_mem (b.pol _ (hT' hk f hf)) (Submodule.smul_mem _ _ (hT₁' hk₁ _ (b.pol f hf)))) (funext fun g => by
    have k := b.rule f hf _ hφ t k₁ k hl 1 (one_mem _) g
    rw [one_mul, s.arch hφ hT, h1, h1, I_smul, I_smul, ← I_right', s₁.arch hψ hT₁] at k
    obtain ⟨l, hl⟩ := s₁.clm hψ g
    rw [← hl, ← hl] at k
    rw [← hl, map_add, map_smul, Pi.zero_apply, smul_eq_mul]
    apply mul_left_cancel₀ hc
    rw [mul_add, k]; ring)
  rw [map_add, map_smul, neg_smul, add_neg_eq_zero] at this
  rw [this, s₁.wdK k₁ hk₁ _ (b.pol f hf) _ hf₁ _ _ (hT₁.2 _) a₁ e]
end PositivityTheory.ThKG.Loc
