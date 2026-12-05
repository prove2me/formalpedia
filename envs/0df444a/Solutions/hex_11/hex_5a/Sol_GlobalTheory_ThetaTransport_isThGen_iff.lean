-- Prove2me | solution 1 for GlobalTheory.ThetaTransport.isThGen_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:19:03.790161+00:00
-- url     : https://prove2.me/submissions/9cd41d44-ab87-4e7e-9aae-23ef6798b150

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckePointLawsOfTransport
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Definitions.hex_98.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSubgroupOfFinite
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_ce.hex_58.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteSurjectiveOfPoints
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_6f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsRigIsoOfBaseChange
import Definitions.hex_d4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeIsogenyThetaGeneratorTransport
import Theorems.hex_36.hex_ae.Thm_Formalism_L2_Pj_exists_frPt_local
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori GlobalTheory.HeckeFrCompare GlobalTheory.ThetaTrace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTransport
open GlobalTheory.CechPic GlobalTheory.HeckePoint GlobalTheory.HeckeCompare GlobalTheory.HeckePointLaw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l}
variable {c : Coeff l} {P : Ideal (𝓞 E)} {p i : ℕ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] {x x' : Sp Ω ⟶ Xo.X}
  {C : Subgroup (Over.mk x ⟶ Xo.univ.t.G)} {Ψ : Gx x ⟶ Gx x'}
omit [IsAlgClosed Ω]
theorem solution [Algebra c.F Ω] (hx : x ≫ Xo.s = sOf c Ω) (s : LB.Sec (PPx x)) :
    IsThGen x s ↔ ¬ ∀ j, s.f j = 0 := by
  have mul : ∀ (a b : Ω) j, scal x (a * b) j = scal x a j * scal x b j := fun a b j => by
    simp [Formalism.L2.Pj.scal, liftFun, toΓ]
  have zero : ∀ j, scal x 0 j = 0 := fun j => by simp [Formalism.L2.Pj.scal, liftFun, toΓ]
  refine ⟨fun h h0 => zero_ne_one ((h s).unique (y₁ := 0) (y₂ := 1) (fun j => by rw [h0, mul_zero])
    fun j => by rw [h0, mul_zero]), fun h u => ?_⟩
  obtain ⟨y, rfl⟩ := exists_frPt_local (c := c) abelianSchemeLaws_all.2.secTwist x hx
  obtain ⟨a, ha, -⟩ := y.gen s
  have a0 : a ≠ 0 := by
    rintro rfl
    exact h fun j => by rw [ha, zero, zero_mul]
  obtain ⟨b, hb, hu⟩ := y.gen u
  refine ⟨b * a⁻¹, fun j => by rw [ha, ← _root_.mul_assoc, ← mul, inv_mul_cancel_right₀ a0, hb], fun d hd => ?_⟩
  rw [← hu (d * a) fun j => by rw [hd, ha, mul, _root_.mul_assoc], mul_inv_cancel_right₀ a0]
