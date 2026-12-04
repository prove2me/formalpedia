-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoFirstChernCocycle.compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:24:49.982807+00:00
-- url     : https://prove2.me/submissions/aaa186f2-58a9-46e8-86c3-1439f0ff7d25

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_77.hex_8a.Thm_GlobalTheory_CompanionTheory_ConeUnit_gamma_nat
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.ConeUnit
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {K : Type} [CommRing K] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)}
namespace GlobalTheory.CompanionTheory.OntoFirstChernCocycle
theorem _root_.solution (D : E.LineData Y) {T T' : Thick (smFun Y q)} (φ : T ⟶ T') (p e : Pt T ⟶ D.Y) (p' e' : Pt T' ⟶ D.Y)
    (hpe : p ≫ D.f = e ≫ D.f) (hpe' : p' ≫ D.f = e' ≫ D.f) (hqp : (qm φ ≫ p) ≫ D.f = p' ≫ D.f) (hee : qm φ ≫ e = e')
    (w : T'.Bˣ) (t : T.Bˣ) (t' : T'.Bˣ)
    (hw : Ideal.Quotient.mk T'.J (w : T'.B) = gam T' (D.u (qm φ ≫ p) p' hqp : Γ(Pt T', ⊤)))
    (ht : Ideal.Quotient.mk T.J (t : T.B) = gam T (D.u p e hpe : Γ(Pt T, ⊤)))
    (ht' : Ideal.Quotient.mk T'.J (t' : T'.B) = gam T' (D.u p' e' hpe' : Γ(Pt T', ⊤))) :
    ((w * (t' * (Units.map φ.φ.toMonoidHom t)⁻¹) : T'.Bˣ) : T'.B) - 1 ∈ T'.J := by
  have h1 : (qm φ ≫ p) ≫ D.f = (qm φ ≫ e) ≫ D.f := by rw [Category.assoc, Category.assoc, hpe]
  have nat := D.nat (qm φ) p e hpe
  have A : Ideal.Quotient.mk T'.J ((Units.map φ.φ.toMonoidHom t : T'.Bˣ) : T'.B) =
      gam T' (D.u (qm φ ≫ p) (qm φ ≫ e) h1 : Γ(Pt T', ⊤)) := by
    change Ideal.quotientMap T'.J φ.φ φ.hle (Ideal.Quotient.mk T.J t) = _
    rw [ht, nat, ← gamma_nat]
    rfl
  have coc := D.coc (qm φ ≫ p) p' e' hqp hpe'
  have uc : D.u (qm φ ≫ p) e' (hqp.trans hpe') = D.u (qm φ ≫ p) (qm φ ≫ e) h1 := by
    subst hee
    rfl
  have B : Ideal.Quotient.mk T'.J (w : T'.B) * Ideal.Quotient.mk T'.J (t' : T'.B) =
      Ideal.Quotient.mk T'.J ((Units.map φ.φ.toMonoidHom t : T'.Bˣ) : T'.B) := by
    rw [A, hw, ht', ← map_mul, ← Units.val_mul, coc, uc]
  rw [← Ideal.Quotient.eq, map_one, Units.val_mul, Units.val_mul, map_mul, map_mul, ← mul_assoc, B, ← map_mul, Units.mul_inv, map_one]
end GlobalTheory.CompanionTheory.OntoFirstChernCocycle
