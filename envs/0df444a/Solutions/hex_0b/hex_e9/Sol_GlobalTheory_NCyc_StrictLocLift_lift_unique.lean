-- Prove2me | solution 1 for GlobalTheory.NCyc.StrictLocLift.lift_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T23:30:44.248212+00:00
-- url     : https://prove2.me/submissions/df5f66dd-d2c0-485e-98a4-5fdcfd6218d3

import Mathlib
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomOfIsStrictHenselisation
import Theorems.hex_0e.hex_2a.Thm_GlobalTheory_EtaleHensel_bijective_residue_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.NCyc GlobalTheory.NCyc.StrictLocLift
namespace GlobalTheory.NCyc.StrictLocLift
theorem _root_.solution {R Q T : Type} [CommRing R] [CommRing Q] [CommRing T] [HenselianLocalRing T]
    (tQ : R →+* Q) (htQ : tQ.Etale) (b : R →+* T) (g₁ g₂ : Q →+* T)
    (h₁ : g₁.comp tQ = b) (h₂ : g₂.comp tQ = b)
    (h : (residue T).comp g₁ = (residue T).comp g₂) : g₁ = g₂ := by
  letI : Algebra R Q := tQ.toAlgebra
  letI : Algebra R T := b.toAlgebra
  haveI : Algebra.Etale R Q := htQ
  let G₁ : Q →ₐ[R] T := { g₁ with commutes' := fun r => DFunLike.congr_fun h₁ r }
  let G₂ : Q →ₐ[R] T := { g₂ with commutes' := fun r => DFunLike.congr_fun h₂ r }
  have := (GlobalTheory.EtaleHensel.bijective_residue_comp R Q T).1 (a₁ := G₁) (a₂ := G₂) (by
    ext q; exact DFunLike.congr_fun h q)
  ext q; exact DFunLike.congr_fun this q
end GlobalTheory.NCyc.StrictLocLift
