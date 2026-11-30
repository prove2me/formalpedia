-- Prove2me | Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:49:49.153142+00:00
-- url     : https://prove2.me/theorems/c5dbbfff-97f0-4fd4-b52e-912e5ed48d6e
-- title:
--   PGen Near Mul
-- statement:
--   Definitions and structural lemmas for PGen Near Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GenNearMul
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {W : Ideal (MRingOver S ι)}
def act (hW : W ≤ Module.annihilator (MRingOver S ι) M) :
    (MRingOver S ι ⧸ W) →ₗ[MRingOver S ι] M →ₗ[MRingOver S ι] M :=
  Submodule.liftQ W (LinearMap.lsmul (MRingOver S ι) M) fun _ hr =>
    LinearMap.mem_ker.mpr (LinearMap.ext fun m => Module.mem_annihilator.mp (hW hr) m)
variable (T : Submonoid (MRingOver S ι))
def locMulFun (hW : W ≤ Module.annihilator (MRingOver S ι) M) (x : LocalizedModule T (MRingOver S ι ⧸ W))
    (y : LocalizedModule T M) : LocalizedModule T M :=
  x.liftOn (fun p => y.liftOn (fun q => LocalizedModule.mk (act hW p.1 q.1) (p.2 * q.2)) (by
      rintro ⟨m, t⟩ ⟨m', t'⟩ ⟨v, hv⟩
      refine LocalizedModule.mk_eq.mpr ⟨v, ?_⟩
      have h := congrArg (fun z => (p.2 : MRingOver S ι) • act hW p.1 z) hv
      simp only [Submonoid.smul_def, Submonoid.coe_mul, map_smul, smul_smul] at h ⊢
      convert h using 2 <;> ring)) (by
    rintro ⟨a, s⟩ ⟨a', s'⟩ ⟨u, hu⟩
    induction y with
    | h m t =>
      simp only [LocalizedModule.liftOn_mk]
      refine LocalizedModule.mk_eq.mpr ⟨u, ?_⟩
      have h := congrArg (fun b => (t : MRingOver S ι) • act hW b m) hu
      simp only [Submonoid.smul_def, Submonoid.coe_mul, map_smul, LinearMap.smul_apply, smul_smul] at h ⊢
      convert h using 2 <;> ring)
theorem locMulFun_mk (hW : W ≤ Module.annihilator (MRingOver S ι) M) (a : MRingOver S ι ⧸ W) (s : T) (m : M)
    (t : T) : locMulFun T hW (LocalizedModule.mk a s) (LocalizedModule.mk m t) =
      LocalizedModule.mk (act hW a m) (s * t) := by
  simp only [locMulFun, LocalizedModule.liftOn_mk]
def locMul (hW : W ≤ Module.annihilator (MRingOver S ι) M) :
    LocalizedModule T (MRingOver S ι ⧸ W) →ₗ[MRingOver S ι] LocalizedModule T M →ₗ[MRingOver S ι]
      LocalizedModule T M :=
  LinearMap.mk₂ (MRingOver S ι) (locMulFun T hW)
    (by
      intro x₁ x₂ y
      induction x₁ with | h a₁ s₁ =>
      induction x₂ with | h a₂ s₂ =>
      induction y with | h m t =>
      rw [LocalizedModule.mk_add_mk, locMulFun_mk, locMulFun_mk, locMulFun_mk, LocalizedModule.mk_add_mk]
      refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, one_smul, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
      module)
    (by
      intro c x y
      induction x with | h a s =>
      induction y with | h m t =>
      rw [LocalizedModule.smul'_mk, locMulFun_mk, locMulFun_mk, map_smul, LinearMap.smul_apply,
        LocalizedModule.smul'_mk])
    (by
      intro x y₁ y₂
      induction x with | h a s =>
      induction y₁ with | h m₁ t₁ =>
      induction y₂ with | h m₂ t₂ =>
      rw [LocalizedModule.mk_add_mk, locMulFun_mk, locMulFun_mk, locMulFun_mk, LocalizedModule.mk_add_mk]
      refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, one_smul, map_add, map_smul,
        smul_add, smul_smul]
      module)
    (by
      intro c x y
      induction x with | h a s =>
      induction y with | h m t =>
      rw [LocalizedModule.smul'_mk, locMulFun_mk, locMulFun_mk, map_smul, LocalizedModule.smul'_mk])
variable {T}
def prodCochain (hW : W ≤ Module.annihilator (MRingOver S ι) M) (u : KH.CechC S ι (MRingOver S ι ⧸ W) 0)
    (z : KH.CechC S ι M 0) : KH.CechC S ι M 0 :=
  fun J => locMul (KH.cellMon S J.1) hW (u J) (z J)
def chartExpOf (c : ∀ k, ι k) (e : K → ℕ) : (Σ k, ι k) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q => if q.2 = c q.1 then e q.1 else 0
def chartMon (c : ∀ k, ι k) (e : K → ℕ) : MRingOver S ι :=
  monomial (chartExpOf c e) 1
end GenNearMul
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


