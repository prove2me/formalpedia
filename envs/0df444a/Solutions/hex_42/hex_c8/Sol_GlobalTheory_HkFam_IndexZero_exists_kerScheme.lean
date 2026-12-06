-- Prove2me | solution 1 for GlobalTheory.HkFam.IndexZero.exists_kerScheme
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:10:36.797935+00:00
-- url     : https://prove2.me/submissions/699adad2-80da-4699-85ce-ed8106c89a0e

import Mathlib
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_8b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjMapIdCompCancel
import Definitions.hex_12.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsHeckeIsog
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_5f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliNonemptyPositiveDim
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPrimeOutsideLevel
import Definitions.hex_ad.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsAdmissibleKernelScheme
import Theorems.hex_84.hex_74.Thm_GlobalTheory_HeckeKerModel_heckeKer_zero
import Theorems.hex_7e.hex_dd.Thm_GlobalTheory_HkFam_IndexZero_kerZero_carries
import Theorems.hex_30.hex_27.Thm_GlobalTheory_ModuliInhabitant_moduli_inhabited
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.HkFam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {S : Scheme.{0}} {s : S ⟶ Sp (KA l)}
namespace IndexZero
open GlobalTheory.HeckeKerModel
end IndexZero
end GlobalTheory.HkFam
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.HkFam
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {S : Scheme.{0}} {s : S ⟶ Sp (KA l)}
open GlobalTheory.HkFam.IndexZero
open GlobalTheory.HeckeKerModel
theorem solution (hr : 1 ≤ D.p + D.q) (l : Level H) (P : Ideal (𝓞 E)) {p : ℕ} (hp : 0 < p) :
    ∃ (Xo : Moduli D l) (Z : KerScheme Xo P p 0) (z : Sp ℂ ⟶ Z.Hk) (y : Sp ℂ ⟶ Xo.X)
      (C : Subgroup (Over.mk y ⟶ Xo.univ.t.G)),
      Z.Carries z y C ∧ Nat.card C = p ^ (2 * (Module.finrank ℚ E / 2 * (D.p + D.q))) := by
  obtain ⟨Xo, y, -⟩ := ModuliInhabitant.moduli_inhabited.1 E H D hr l
  exact ⟨Xo, kerZero Xo P hp, y, y, _, kerZero_carries Xo P hp ℂ y, (heckeKer_tors Xo.univ P hp ℂ y).2.2.2.2.1⟩
