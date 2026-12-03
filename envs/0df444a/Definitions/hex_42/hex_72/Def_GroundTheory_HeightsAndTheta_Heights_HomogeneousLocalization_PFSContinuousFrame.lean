-- Prove2me | Definitions.hex_42.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSContinuousFrame
-- name    : GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSContinuousFrame
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T02:39:54.09739+00:00
-- url     : https://prove2.me/theorems/42726281-d309-5d9b-b449-e8d8f14e976c
-- title:
--   PFSContinuous Frame
-- statement:
--   Definitions and structural lemmas for PFSContinuous Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSContinuousFrame.lean

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e6.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_fsNormPoly_34a9669c2a23
import Theorems.hex_91.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_fibreEquiv_fibreMk_f2523032aa5c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
namespace SectionsLatticeFS
open ProjScheme
lemma rep_ne_zero_of_mem_chartDomain {N : ℕ} {j : Fin (N + 1)} {v : CP N}
    (hv : v ∈ CP.chartDomain j) : v.rep j ≠ 0 := by
  have h := CP.mk_mem_chartDomain j v.rep v.rep_nonzero
  rw [Projectivization.mk_rep] at h
  exact h.mp hv
lemma norm_rep_pow_div {N : ℕ} (n : ℕ) (j : Fin (N + 1)) (v : CP N) :
    ‖v.rep j‖ ^ n / norm2 v.rep ^ n =
      CP.fsNormPoly n ((MvPolynomial.X j : MvPolynomial (Fin (N + 1)) ℂ) ^ n) v := by
  simp [CP.fsNormPoly, norm_pow]
theorem continuousOn_chart (h₁ : FSIndex.Statement.{u}) (h₂ : ComplexMetric.RegularContinuous.Statement.{u})
    {A : Type u} [CommRing A] {N n : ℕ} (ρ : A →+* ℂ) {U : (self A N).X.Opens}
    (e : ((preMod (self A N).X).obj (twistN A N n)).obj (op U)) (j : Fin (N + 1)) :
    ContinuousOn (fun y : {x : (self A N).complexPoints ρ // (self A N).point x ∈ U} =>
        fsFibreNorm n ρ y.1 ((self A N).sectionValue y.1 y.2 e))
      {y | y.1.1 ∈ CP.chartDomain j} := by
  let V : (self A N).X.Opens := U ⊓ ProjSpace.stdOpen A N j
  have hVU : V ≤ U := inf_le_left
  have hVj : V ≤ ProjSpace.stdOpen A N j := inf_le_right

  obtain ⟨f, hf⟩ := (isBasisOn_frame (A := A) j n V hVj).2 (resM _ hVU e)
  have hV : ∀ y : {y : {x : (self A N).complexPoints ρ // (self A N).point x ∈ U} //
      y.1.1 ∈ CP.chartDomain j}, (self A N).point y.1.1 ∈ V := fun y =>
    ⟨y.1.2, point_mem_stdOpen y.1.1 (rep_ne_zero_of_mem_chartDomain y.2)⟩
  let ι := fun y : {y : {x : (self A N).complexPoints ρ // (self A N).point x ∈ U} //
      y.1.1 ∈ CP.chartDomain j} => (⟨y.1.1, hV y⟩ : {x : (self A N).complexPoints ρ // (self A N).point x ∈ V})
  have hι : Continuous ι :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

  have hval : ∀ y : {y : {x : (self A N).complexPoints ρ // (self A N).point x ∈ U} //
      y.1.1 ∈ CP.chartDomain j},
      fsFibreNorm n ρ y.1.1 ((self A N).sectionValue y.1.1 y.1.2 e) =
        ‖(self A N).evalAtPoint y.1.1 (germR (hV y) f)‖ *
          CP.fsNormPoly n ((MvPolynomial.X j : MvPolynomial (Fin (N + 1)) ℂ) ^ n) y.1.1.1 := by
    intro y
    have hyj := rep_ne_zero_of_mem_chartDomain y.2
    have hp := point_mem_stdOpen y.1.1 hyj
    rw [h₁ A N n ρ y.1.1 j hyj, mul_div_assoc, norm_rep_pow_div]
    congr 2
    change (Via.ofComplex ((self A N).evalAtPoint y.1.1)).symm
      (fibreEquiv (X := (self A N).X) (L := twistN A N n) ((self A N).evalAtPoint y.1.1) hp
        (isBasisOn_frame (A := A) j n)
        (fibreMk (X := (self A N).X) (twistN A N n) ((self A N).evalAtPoint y.1.1) 1
          (germM (X := (self A N).X) (L := twistN A N n) y.1.2 e))) = _
    rw [← germM_resM hVU (hV y) e, ← hf, germM_smul, germM_resM hVj (hV y)]
    have key := fibreEquiv_fibreMk (φ := (self A N).evalAtPoint y.1.1) hp
      (isBasisOn_frame (A := A) j n) 1 (germR (hV y) f)
    rw [mul_one] at key
    exact (congrArg (Via.ofComplex ((self A N).evalAtPoint y.1.1)).symm key).trans
      (RingEquiv.symm_apply_apply _ _)
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun y : {y : {x : (self A N).complexPoints ρ // (self A N).point x ∈ U} //
      y.1.1 ∈ CP.chartDomain j} =>
        ‖(self A N).evalAtPoint y.1.1 (germR (hV y) f)‖ *
          CP.fsNormPoly n ((MvPolynomial.X j : MvPolynomial (Fin (N + 1)) ℂ) ^ n) y.1.1.1 :=
    (continuous_norm.comp ((h₂ A N (self A N) ρ V f).comp hι)).mul
      ((CP.continuous_fsNormPoly (MvPolynomial.isHomogeneous_X_pow j n)).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
  exact hc.congr fun y => (hval y).symm
theorem FSContinuousFrame.proof (h₁ : FSIndex.Statement.{u})
    (h₂ : ComplexMetric.RegularContinuous.Statement.{u}) : FSContinuousFrame.Statement.{u} := by
  intro A _ N n ρ U e _
  rw [continuous_iff_continuousAt]
  intro y₀
  let j := CP.chartIndex y₀.1.1
  have hW : IsOpen {y : {x : (self A N).complexPoints ρ // (self A N).point x ∈ U} |
      y.1.1 ∈ CP.chartDomain j} :=
    (CP.isOpen_chartDomain j).preimage
      (continuous_subtype_val.comp continuous_subtype_val :
        Continuous fun y : {x : (self A N).complexPoints ρ // (self A N).point x ∈ U} => y.1.1)
  exact (continuousOn_chart h₁ h₂ ρ e j).continuousAt
    (hW.mem_nhds (CP.mem_chartDomain_chartIndex y₀.1.1))
example (h₁ : FSIndex.Statement.{0}) (h₂ : ComplexMetric.RegularContinuous.Statement.{0}) :
    Continuous fun y : {x : (self (NumberField.RingOfIntegers ℚ) 1).complexPoints
        (intEmb (Rat.castHom ℂ)) // (self _ 1).point x ∈ ProjSpace.stdOpen _ 1 0} =>
      fsFibreNorm 1 _ y.1 ((self _ 1).sectionValue y.1 y.2 (stdFrame _ 0 1)) :=
  FSContinuousFrame.proof h₁ h₂ _ _ _ _ _ _ (isBasisOn_frame 0 1)
end SectionsLatticeFS
end
end GroundTheory.Heights₂.Heights


