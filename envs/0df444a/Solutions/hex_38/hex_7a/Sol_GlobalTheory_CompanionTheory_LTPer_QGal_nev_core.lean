-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.QGal.nev_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:06:38.729149+00:00
-- url     : https://prove2.me/submissions/7ebdc49e-b4c1-45fe-8e05-1d14a59c3d4c

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_e0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateCommutingSeriesUnique
import Theorems.hex_94.hex_b5.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_ltIter_congr
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_CompanionTheory_LTPer_QGal_nev_iter
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.QGal
variable {R C : Type} [CommRing R] [CommRing C] [Algebra R C]
namespace GlobalTheory.CompanionTheory.LTPer.QGal
theorem _root_.solution {y u c s : C} (hy : IsNilpotent y) (π : R) (q : ℕ) (hq : q ≠ 0)
    (hqs : (q : C) = algebraMap R C π * s) {φ : PowerSeries R}
    (h0 : PowerSeries.constantCoeff φ = 0)
    (hc : PowerSeries.subst φ (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R)
      = PowerSeries.subst (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q : PowerSeries R) φ) (n : ℕ)
    (h1 : nev y φ - u = algebraMap R C π * c) (hw : algebraMap R C π ^ (n + 1) = 0) :
    nev (ltIter (algebraMap R C π) q n y) φ = ltIter (algebraMap R C π) q n u := by
  obtain ⟨d, hd⟩ := ltIter_congr _ s q hqs _ _ c h1 n
  rw [nev_iter hy π q hq h0 hc]
  rw [hw, zero_mul] at hd
  exact sub_eq_zero.1 hd
end GlobalTheory.CompanionTheory.LTPer.QGal
