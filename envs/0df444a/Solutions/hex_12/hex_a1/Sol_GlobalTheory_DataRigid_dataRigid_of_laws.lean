-- Prove2me | solution 1 for GlobalTheory.DataRigid.dataRigid_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:14.665868+00:00
-- url     : https://prove2.me/submissions/62731455-98ab-40d2-8637-14f2ac946749

import Mathlib
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BeTransSymmOfWitData
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsWitDataLevelAgree
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_b8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjectiveClosed
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Theorems.hex_98.hex_e2.Thm_GlobalTheory_HostModel_exists_common_field
import Theorems.hex_5c.hex_db.Thm_GlobalTheory_MatchRigid_lattice_eq
import Theorems.hex_e2.hex_29.Thm_GlobalTheory_MatchRigid_map_eq
import Theorems.hex_58.hex_6d.Thm_GlobalTheory_ThetaShiftProofs_be_self_eq_of_witData
import Theorems.hex_72.hex_6c.Thm_GlobalTheory_rigidified_iso_unique
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.DataRigid
open GlobalTheory.MatchRigid
theorem solution (hL : Laws) : DataRigidSt := by
  intro E _ _ _ H D l c k _ bF a P _ oP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ d₁ d₂ hlev
  have W₁ : GlobalTheory.LN.Match a PowerSeries.C PowerSeries.X P.toPre oP φ₁ he₁ w₁ e₁ := d₁
  have W₂ : GlobalTheory.LN.Match a PowerSeries.C PowerSeries.X P.toPre oP φ₂ he₂ w₂ e₂ := d₂
  obtain ⟨F, _, _, _, _, hF⟩ := GlobalTheory.HostModel.exists_common_field k
  have : CharZero k := charZero_of_injective_ringHom bF.injective
  have : CharZero F := charZero_of_injective_ringHom ((algebraMap (FractionRing k) F).comp (algebraMap k _)).injective
  have hM : (l.M : F) ≠ 0 := Nat.cast_ne_zero.2 (lt_of_lt_of_le three_pos l.three_le).ne'
  have hrz : ∃ r z : c.F, ((RingHom.id c.F r : c.F) : ℂ) = H.rt0 ∧ ((RingHom.id c.F z : c.F) : ℂ) = zeta l.A :=
    ⟨⟨H.rt0, c.le (IntermediateField.subset_adjoin _ _ (by simp))⟩,
      ⟨zeta l.A, c.le (IntermediateField.subset_adjoin _ _ (by simp))⟩, rfl, rfl⟩
  have hl := fun v hv q₀ q₁ q₂ hq (t₁ : IsTransport a w₁ e₁ _ q₀ q₁) (t₂ : IsTransport a w₂ e₂ _ q₀ q₂) =>
    hlev F _ hF rfl l.M (a.eta v) (Or.inr ⟨rfl, v, hv, HEq.rfl⟩) q₀ q₁ q₂ hq t₁.1 t₂.1 t₁.2 t₂.2
  have hφ := map_eq P.tau_bimult W₁ W₂ hF rfl hrz hl hL hM
  refine ⟨hφ, lattice_eq P.tau_bimult W₁ W₂ hF rfl hrz hl hL hM fun y => ?_, ?_⟩
  · exact GlobalTheory.ThetaShiftProofs.be_self_eq_of_witData a P oP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ d₁ d₂ _ _ (by simp)
  · subst hφ
    exact heq_of_eq (rigidified_iso_unique hL.globalFns P.toPre.P a.D₀.P.isLB φ₁ w₁ w₂ W₁.2.1 W₂.2.1 _ _ W₁.2.2.1
      W₂.2.2.1)
