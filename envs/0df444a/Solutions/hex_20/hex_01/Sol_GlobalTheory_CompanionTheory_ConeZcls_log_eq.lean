-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZcls.log_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:35.147901+00:00
-- url     : https://prove2.me/submissions/fd0ed97f-891d-41eb-99c7-d816501e29ad

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Theorems.hex_f7.hex_de.Thm_GlobalTheory_CompanionTheory_ConeZcls_eps_sub
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_CompanionTheory_ConeZcls_rr_eq
import Theorems.hex_0c.hex_a0.Thm_GlobalTheory_CompanionTheory_ConeZcls_plogK_map
import Theorems.hex_6c.hex_ec.Thm_GlobalTheory_CompanionTheory_ConeZcls_plog_mul
import Theorems.hex_c6.hex_58.Thm_GlobalTheory_CompanionTheory_ConeZcls_inv_sub
import Theorems.hex_1c.hex_c9.Thm_GlobalTheory_CompanionTheory_ConeZcls_mul_sub_mem
import Theorems.hex_0a.hex_45.Thm_GlobalTheory_CompanionTheory_ConeZcls_plog_inv
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcls
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {C : Type 1} [Category.{0} C]
  {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
namespace GlobalTheory.CompanionTheory.ConeZcls
theorem _root_.solution (Λ Λ' : CLiftK g D) (v : ∀ c, (g.obj c).Bˣ)
    (hv : ∀ c, Ideal.Quotient.mk (g.obj c).J ((v c : (g.obj c).Bˣ) : (g.obj c).B) =
      ub (Λ.p c) (Λ'.p c) ((Λ.hp c).trans (Λ'.hp c).symm)) (s : ℕ) (hs : ∀ c, (g.obj c).pdPow s = ⊥)
    {c₀ c₁ c₂ : C} (φ : c₀ ⟶ c₁) (ψ : c₁ ⟶ c₂) (χ : c₀ ⟶ c₂) (hχ : χ = φ ≫ ψ)
    (hr : ((rr Λ φ ψ χ : (g.obj c₂).Bˣ) : (g.obj c₂).B) - 1 ∈ (g.obj c₂).J) :
    plogK (g.obj c₂).δ s (((rr Λ' φ ψ χ : (g.obj c₂).Bˣ) : (g.obj c₂).B) - 1) =
      plogK (g.obj c₂).δ s (((rr Λ φ ψ χ : (g.obj c₂).Bˣ) : (g.obj c₂).B) - 1) +
        ((g.map ψ).φ (ee Λ Λ' v s φ) + ee Λ Λ' v s ψ - ee Λ Λ' v s χ) := by
  have e0 := eps_sub Λ Λ' v hv φ
  have e1 := eps_sub Λ Λ' v hv ψ
  have e2 := eps_sub Λ Λ' v hv χ
  have e0' : ((Units.map (g.map ψ).φ.toMonoidHom (eps Λ Λ' v φ) : (g.obj c₂).Bˣ) : (g.obj c₂).B) - 1 ∈ (g.obj c₂).J := by
    have := (g.map ψ).hle e0
    simpa using this
  have hm : plogK (g.obj c₂).δ s (((Units.map (g.map ψ).φ.toMonoidHom (eps Λ Λ' v φ) : (g.obj c₂).Bˣ) : (g.obj c₂).B) - 1) =
      (g.map ψ).φ (ee Λ Λ' v s φ) := by
    unfold ee
    rw [plogK_map (g.map ψ) s e0]
    simp
  rw [rr_eq Λ Λ' v φ ψ χ hχ,
    plog_mul _ s (hs _) _ _ (mul_sub_mem _ _ _ (mul_sub_mem _ _ _ hr e0') e1) (inv_sub _ _ e2),
    plog_mul _ s (hs _) _ _ (mul_sub_mem _ _ _ hr e0') e1, plog_mul _ s (hs _) _ _ hr e0',
    plog_inv _ s (hs _) _ e2, hm]
  unfold ee
  ring
end GlobalTheory.CompanionTheory.ConeZcls
