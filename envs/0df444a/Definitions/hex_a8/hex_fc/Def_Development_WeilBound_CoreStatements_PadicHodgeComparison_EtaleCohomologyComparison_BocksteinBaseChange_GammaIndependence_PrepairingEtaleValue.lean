-- Prove2me | Definitions.hex_a8.hex_fc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PrepairingEtaleValue
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PrepairingEtaleValue
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:24.723662+00:00
-- url     : https://prove2.me/theorems/a8fc1474-6d04-59c9-a8e4-95bb3c329123
-- title:
--   Prepairing Etale Value
-- statement:
--   Definitions and structural lemmas for Prepairing Etale Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/GammaIndependence/PrepairingEtaleValue.lean

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_dc.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_GammaKey
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_c6.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullTId
import Theorems.hex_f5.hex_96.Thm_CrystallineSemistableComparison_gamma_act
import Theorems.hex_57.hex_76.Thm_CrystallineSemistableComparison_gamma_cup
import Theorems.hex_ec.hex_8d.Thm_CrystallineSemistableComparison_gamma_fil
import Theorems.hex_66.hex_24.Thm_CrystallineSemistableComparison_gamma_key
import Theorems.hex_bc.hex_ac.Thm_CrystallineSemistableComparison_gamma_nat
import Theorems.hex_df.hex_f3.Thm_CrystallineSemistableComparison_gamma_smul
import Theorems.hex_6b.hex_63.Thm_CrystallineSemistableComparison_pullR_genMap_id
import Theorems.hex_e0.hex_88.Thm_CrystallineSemistableComparison_pullT_id
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_f0.hex_02.Thm_P2M_CrystallineSemistableComparison_gamma_lin__064a0e778c06
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
def tmV (M : Model l K) (n : ℕ) (z : ℚ_[l]) (u : M.T n) : M.V n := (z ⊗ₜ[ℤ_[l]] u : ℚ_[l] ⊗[ℤ_[l]] M.T n)
theorem toV_eq (M : Model l K) (n : ℕ) (u : M.T n) : M.toV n u = tmV M n 1 u := rfl
theorem V_induction {M : Model l K} {n : ℕ} {p : M.V n → Prop} (v : M.V n) (h0 : p 0)
    (ht : ∀ z u, p (tmV M n z u)) (ha : ∀ x y, p x → p y → p (x + y)) : p v :=
  TensorProduct.induction_on (R := ℤ_[l]) (M := ℚ_[l]) (N := M.T n) (motive := p) v h0 ht ha
theorem act_tmV (M : Model l K) (n : ℕ) (σ : K.fixingSubgroup) (z : ℚ_[l]) (u : M.T n) :
    M.act n σ (tmV M n z u) = tmV M n z (M.actT n σ u) := rfl
theorem pullV_tmV {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (n : ℕ) (z : ℚ_[l]) (w : N.T n) :
    Model.pullV u hu n (tmV N n z w) = tmV M n z (Model.pullT u hu n w) := rfl
theorem smul_tmV (M : Model l K) (n : ℕ) (c z : ℚ_[l]) (u : M.T n) : c • tmV M n z u = tmV M n (c * z) u :=
  TensorProduct.smul_tmul' c z _
variable {R : Per l K} {G : Model l K → Prop} {D : Dat R} (hF : R.Facts) (hL : D.Laws G) (E : EMap G D)
  (β : BMap G D) (κ : PMap G D)
theorem gammaE_nat {M N : Model l K} {u : M.X ⟶ N.X} {hu : u ≫ N.p = M.p} {a : D.Ch M} {b : D.Ch N}
    (m : D.Mo u hu a b) (hM : G M) (hN : G N) (n : ℕ) (w : N.T n) (φ : Module.Dual K (HdR M.q n)) :
    gamma hF β κ a n (E.e a n (Model.pullT u hu n w)) φ =
      gamma hF β κ b n (E.e b n w) (φ ∘ₗ pullR n (Model.genMap u hu) (Model.genMap_q u hu)) := by
  rw [E.nat m hM hN, gamma_nat hF β κ m hM hN]
theorem gammaE_id {M : Model l K} {a a' : D.Ch M} (m : D.Mo (𝟙 M.X) (Category.id_comp _) a' a) (hM : G M) (n : ℕ)
    (u : M.T n) (φ : Module.Dual K (HdR M.q n)) :
    gamma hF β κ a' n (E.e a' n u) φ = gamma hF β κ a n (E.e a n u) φ := by
  have := gammaE_nat hF E β κ m hM hM n u φ
  rw [pullT_id, LinearMap.id_apply, pullR_genMap_id, LinearMap.comp_id] at this
  exact this
include hL in

theorem gammaE_indep {M : Model l K} (hM : G M) (a a' : D.Ch M) (n : ℕ) (u : M.T n) (φ : Module.Dual K (HdR M.q n)) :
    gamma hF β κ a n (E.e a n u) φ = gamma hF β κ a' n (E.e a' n u) φ := by
  obtain ⟨b, ⟨m₁⟩, ⟨m₂⟩⟩ := hL.refine M M (𝟙 M.X) (Category.id_comp _) hM hM a a'
  rw [← gammaE_id hF E β κ m₁ hM, gammaE_id hF E β κ m₂ hM]
def cV {M : Model l K} (hM : G M) (a : D.Ch M) (n : ℕ) : M.V n →+ (Module.Dual K (HdR M.q n) →+ R.B) :=
  (TensorProduct.liftAddHom (R := ℤ_[l]) (M := ℚ_[l]) (N := M.T n)
    (AddMonoidHom.mk' (fun z => AddMonoidHom.mk' (fun u =>
      AddMonoidHom.mk' (fun φ => R.q z * gamma hF β κ a n (E.e a n u) φ) (by intros; simp [mul_add]))
        (by intros; ext; simp [mul_add])) (by intros; ext; simp [add_mul]))
    (by
      intro r z u
      ext φ
      simp only [AddMonoidHom.mk'_apply]
      rw [E.lin a hM n r u, gamma_smul hF β κ hM, hF.thetaSetup_structureMap_comp, Algebra.smul_def, map_mul]
      simp only [PadicInt.algebraMap_apply]
      ring) :
    ℚ_[l] ⊗[ℤ_[l]] M.T n →+ (Module.Dual K (HdR M.q n) →+ R.B))
theorem cV_tmV {M : Model l K} (hM : G M) (a : D.Ch M) (n : ℕ) (z : ℚ_[l]) (u : M.T n) (φ : Module.Dual K (HdR M.q n)) :
    cV hF E β κ hM a n (tmV M n z u) φ = R.q z * gamma hF β κ a n (E.e a n u) φ := by
  unfold cV tmV
  erw [TensorProduct.liftAddHom_tmul]
  rfl
def a0 (M : Model l K) (hM : G M) : D.Ch M := Classical.choice (hL.ch M hM)
open Classical in

def cP (M : Model l K) (n : ℕ) : M.V n →+ (Module.Dual K (HdR M.q n) →+ R.B) :=
  if hM : G M then cV hF E β κ hM (a0 hL M hM) n else 0
theorem cP_tmV {M : Model l K} (hM : G M) (n : ℕ) (z : ℚ_[l]) (u : M.T n) (φ : Module.Dual K (HdR M.q n)) :
    cP hF hL E β κ M n (tmV M n z u) φ = R.q z * gamma hF β κ (a0 hL M hM) n (E.e _ n u) φ := by
  rw [cP, dif_pos hM, cV_tmV]
theorem cP_toV {M : Model l K} (hM : G M) (a : D.Ch M) (n : ℕ) (u : M.T n) (φ : Module.Dual K (HdR M.q n)) :
    cP hF hL E β κ M n (M.toV n u) φ = gamma hF β κ a n (E.e a n u) φ := by
  rw [toV_eq, cP_tmV hF hL E β κ hM, map_one, one_mul, gammaE_indep hF hL E β κ hM]
theorem cP_not {M : Model l K} (hM : ¬ G M) (n : ℕ) (v : M.V n) (φ : Module.Dual K (HdR M.q n)) :
    cP hF hL E β κ M n v φ = 0 := by
  rw [cP, dif_neg hM]; rfl
include hL in

theorem isPow_beta (hE : EtSide G) {M : Model l K} (hM : G M) (a : D.Ch M) (x : (D.H a).N 2) (hx : D.c1H a x) :
    ∀ (k : ℕ) (z : (D.H a).N (2 * k)), IsPow (N := (D.H a).N) (D.H a).one (D.H a).cup x k z →
      ∃ v : M.T (2 * k), β.β a (2 * k) z = R.t ^ k • E.e a (2 * k) v := by
  intro k
  induction k with
  | zero =>
    intro z h
    obtain ⟨v₀, hv₀⟩ := E.one a hM
    exact ⟨v₀, by rw [pow_zero, one_smul]; exact hL.one_uniq a _ _ (β.one a hM z h) hv₀⟩
  | succ k ih =>
    intro z h
    obtain ⟨y, hy, hc⟩ := h
    obtain ⟨v, hv⟩ := ih y hy
    obtain ⟨v₁, hv₁⟩ := E.c1 a hM
    have e₁ := hL.first_chern_class_unique a _ _ (β.c1 a hM x hx) hv₁
    obtain ⟨w, hw⟩ := hE.cup_ex M v v₁
    have hA := hL.cup_smul a (R.t ^ k) R.t _ _ _ (E.cup a hM v v₁ w hw)
    have hB := β.cup a hM y x z hc
    rw [hv, e₁] at hB
    exact ⟨w, (hL.cup_uniq a _ _ _ _ hB hA).trans (by rw [pow_succ]; exact rfl)⟩
def preP (hE : EtSide G) : Pre G R where
  c := cP hF hL E β κ
  cupR := κ.cupR
  lin M n z v φ := by
    by_cases hM : G M
    · refine V_induction (p := fun v => cP hF hL E β κ M n (z • v) φ = R.q z * cP hF hL E β κ M n v φ) v ?_ ?_ ?_
      · simp only [smul_zero, map_zero, AddMonoidHom.zero_apply, mul_zero]
      · intro z' u
        rw [smul_tmV, cP_tmV hF hL E β κ hM, cP_tmV hF hL E β κ hM, map_mul, mul_assoc]
      · intro x y hx hy
        simp only [smul_add, map_add, AddMonoidHom.add_apply, hx, hy, mul_add]
    · rw [cP_not hF hL E β κ hM, cP_not hF hL E β κ hM, mul_zero]
  lin' M n k v φ := by
    by_cases hM : G M
    · refine V_induction (p := fun v => cP hF hL E β κ M n v (k • φ) = R.o k * cP hF hL E β κ M n v φ) v ?_ ?_ ?_
      · simp only [map_zero, AddMonoidHom.zero_apply, mul_zero]
      · intro z u
        rw [cP_tmV hF hL E β κ hM, cP_tmV hF hL E β κ hM, gamma_lin' hF β κ hM]
        ring
      · intro x y hx hy
        simp only [map_add, AddMonoidHom.add_apply, hx, hy, mul_add]
    · rw [cP_not hF hL E β κ hM, cP_not hF hL E β κ hM, mul_zero]
  fin := κ.fin
  top := κ.top
  cupR_fil := κ.cupR_fil
  equi M n hM σ v φ := by
    refine V_induction (p := fun v => cP hF hL E β κ M n (M.act n σ v) φ = R.σ σ (cP hF hL E β κ M n v φ)) v ?_ ?_ ?_
    · simp only [map_zero, AddMonoidHom.zero_apply]
    · intro z u
      rw [act_tmV, cP_tmV hF hL E β κ hM, cP_tmV hF hL E β κ hM, E.act _ hM, gamma_act hF β κ hL hM, map_mul, hF.σ_q]
    · intro x y hx hy
      simp only [map_add, AddMonoidHom.add_apply, hx, hy]
  fil M n hM r v φ hφ := by
    refine V_induction (p := fun v => R.tB ^ r * cP hF hL E β κ M n v φ ∈ R.P) v ?_ ?_ ?_
    · simp only [map_zero, AddMonoidHom.zero_apply, mul_zero]
      exact R.P.zero_mem
    · intro z u
      rw [cP_tmV hF hL E β κ hM, mul_left_comm]
      exact R.P.mul_mem (hF.q_mem z) (gamma_fil hF β κ hM n r _ φ hφ)
    · intro x y hx hy
      rw [map_add, AddMonoidHom.add_apply, mul_add]
      exact R.P.add_mem hx hy
  nat M N u hu n hM hN v φ := by
    refine V_induction (p := fun v => cP hF hL E β κ M n (Model.pullV u hu n v) φ =
      cP hF hL E β κ N n v (φ ∘ₗ pullR n (Model.genMap u hu) (Model.genMap_q u hu))) v ?_ ?_ ?_
    · simp only [map_zero, AddMonoidHom.zero_apply]
    · intro z w
      rw [pullV_tmV, cP_tmV hF hL E β κ hM, cP_tmV hF hL E β κ hN]
      congr 1
      obtain ⟨a', -, ⟨m⟩⟩ := hL.refine M N u hu hM hN (a0 hL M hM) (a0 hL N hN)
      rw [gammaE_indep hF hL E β κ hM (a0 hL M hM) a', gammaE_nat hF E β κ m hM hN]
    · intro x y hx hy
      simp only [map_add, AddMonoidHom.add_apply, hx, hy]
  cup M hM := by
    intro i j x y z hxyz m m' b b' φ
    simp only [cP_toV hF hL E β κ hM (a0 hL M hM)]
    exact gamma_cup hF β κ hL hM _ _ _ (E.cup _ hM x y z hxyz) b b' φ
  c1 M hM d hd := by
    obtain ⟨x, z, φ, hx, hz, hu⟩ := κ.c1 (a0 hL M hM) hM d hd
    obtain ⟨v, hv⟩ := isPow_beta hL E β hE hM _ x hx d z hz
    refine ⟨M.toV (2 * d) v, φ, ?_⟩
    rw [cP_toV hF hL E β κ hM (a0 hL M hM)]
    rw [gamma_key hF β κ hM hv, map_pow] at hu
    exact hu
def PrepairingEtaleValue : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (R : Per l K)
  (G : Model l K → Prop) (D : Dat R) (hF : R.Facts), EtSide G → D.Laws G → ∀ (E : EMap G D) (β : BMap G D) (κ : PMap G D),
    ∃ P : Pre G R, (∀ (G' : Model l K → Prop) (S : Subring R.B), (R.tB)⁻¹ ∈ S → (∀ z, R.q z ∈ S) → D.Span G' S →
      ∀ M, G M → G' M → ∀ n, P.Span M n S) ∧
      ∀ M, G M → ∀ (a : D.Ch M) (n : ℕ) (v : M.T n) (φ : Module.Dual K (HdR M.q n)),
        P.c M n (M.toV n v) φ = gamma hF β κ a n (E.e a n v) φ
end CrystallineSemistableComparison


