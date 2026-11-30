-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_HopfC_Wedge_form__Multi_344f35d4e249
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:22:23.201393+00:00
-- url     : https://prove2.me/submissions/a2c53c2d-513f-4f4a-b11e-597de2c168cc

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
namespace GlobalTheory.CompanionTheory.HopfC.Wedge
theorem _root_.solution (l l' : Module.Dual R V) (v : Fin 2 → V) :
    form l l' (exteriorPower.ιMulti R 2 v) = l (v 0) * l' (v 1) - l' (v 0) * l (v 1) := by
  rw [GlobalTheory.CompanionTheory.HopfC.Wedge.form, exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_two]
  simp
end GlobalTheory.CompanionTheory.HopfC.Wedge
