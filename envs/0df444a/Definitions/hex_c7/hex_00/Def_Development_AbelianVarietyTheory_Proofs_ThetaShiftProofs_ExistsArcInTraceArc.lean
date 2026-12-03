-- Prove2me | Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcInTraceArc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:03:37.31989+00:00
-- url     : https://prove2.me/theorems/c70050ef-ef43-598a-898d-60e7db0ab2c6
-- title:
--   Exists Arc In Trace Arc
-- statement:
--   Definitions and structural lemmas for Exists Arc In Trace Arc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcInTraceArc.lean

import Mathlib
import Definitions.hex_03.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnalyticTorusPointBaseEqHolUnifEx
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_8c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionPairingValuesOfFamiliesValues
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_5c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcLiftExtensionLargerClosedField
import Theorems.hex_92.hex_fc.Thm_GlobalTheory_AnPairing_tauBimult
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_21.hex_c1.Thm_GlobalTheory_HostModel_trForm_adj
import Theorems.hex_37.hex_31.Thm_GlobalTheory_HostModel_trForm_pos
import Theorems.hex_45.hex_9d.Thm_GlobalTheory_HostModel_trForm_symm
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcOfModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TorusExt ArcExt
open scoped CategoryTheory.Obj
def root (n : ℕ) (x : ℤ) : ℂˣ := Units.mk0 (Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ) / n)) (Complex.exp_ne_zero _)
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
section Torsion
variable {O : Type} [CommRing O] [StarRing O] {D₀ : DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
def evPt : ∀ n : ℕ, d.A.La → QkPt D₀ ℂ n
  | 0, _ => qkZero (AnPairing.tauBimult d) ℂ 0
  | n + 1, a => d.qk (n + 1) a
theorem algebraMap_comp : (algebraMap ℂ (FractionRing ℂ)).comp (algebraMap (FractionRing ℂ) ℂ) =
    algebraMap (FractionRing ℂ) (FractionRing ℂ) :=
  IsLocalization.ringHom_ext (nonZeroDivisors ℂ) (RingHom.ext fun x =>
    congrArg (algebraMap ℂ (FractionRing ℂ)) (IsScalarTower.algebraMap_apply ℂ (FractionRing ℂ) ℂ x).symm)
def fracPt (k : ℕ) [NeZero k] (a : d.A.La) : QkPt D₀ (FractionRing ℂ) k :=
  qkExt (AnPairing.tauBimult d) (algebraMap ℂ (FractionRing ℂ)) algebraMap_comp (d.qk k a)
end Torsion
section Tate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {D₀ : DegPre ℂ}
  [Module (𝓞 E) D₀.X] {oa : letI := H.starRing; D₀.OAct (𝓞 E)} (d : letI := H.starRing; GtDict D₀ oa)
end Tate
section Toric
open HostModel ToricData ToricDict Out.Inh Out.InhTate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (l : Geo.Tor.Level H)
def traceArc : letI := H.starRing; AnArc (𝓞 E) :=
  letI := H.starRing
  AnArc.ofForm (𝓞 E) (𝓞 E) (arcForm l) (fun y z => congrArg ((2 * l.M' : ℤ) * ·) (trForm_symm H y z))
    (fun _ hy => mul_pos (mul_pos two_pos (Int.natCast_pos.2 (LevelExist.M'_pos l))) (trForm_pos H hy))
    (fun a y z => congrArg ((2 * l.M' : ℤ) * ·) (trForm_adj H a y z)) fun y => ⟨l.M' * trForm H y y, mul_assoc _ _ _⟩
def traceIso : letI := H.starRing; (hypDatum H).La ≃ₗ[𝓞 E] (traceArc l).La :=
  letI := H.starRing
  { toFun v := .mk v.1 (ConjDual.toDual H (-v.2)).toAddMonoidHom 0
    invFun w := (w.y, -(ConjDual.toDual H).symm (AddMonoidHom.toIntLinearMap w.n))
    map_add' _ _ := AnArc.La.ext rfl (AddMonoidHom.ext fun _ => neg_add _ _) (add_zero _).symm
    map_smul' _ _ := AnArc.La.ext rfl (AddMonoidHom.ext fun _ => rfl) (Subtype.ext (Subsingleton.elim (α := Fin 0 → ℂ) _ _))
    left_inv _ := Prod.ext rfl (neg_neg _)
    right_inv _ := AnArc.La.ext rfl (AddMonoidHom.ext fun _ => neg_neg _)
      (Subtype.ext (Subsingleton.elim (α := Fin 0 → ℂ) _ _)) }
end Toric
end GlobalTheory.ArcOfModel


