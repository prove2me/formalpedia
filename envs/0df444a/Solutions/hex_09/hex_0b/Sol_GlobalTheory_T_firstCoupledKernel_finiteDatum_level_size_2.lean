-- Prove2me | solution 2 for GlobalTheory.T.firstCoupledKernel_finiteDatum_level_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:39.873483+00:00
-- url     : https://prove2.me/submissions/f67fa0f3-8921-46ff-a920-870d4a399db4

import Mathlib
import Definitions.hex_ba.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstCoupledKernelFiniteDatumLevelSize
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_ca.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstCoupledKernelFiniteDatumLevelSizeStatement
import Theorems.hex_99.hex_6c.Thm_GlobalTheory_Core_Ht2_DatOneS_smallDatum_xiCpl1_sharp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (CY : ℝ) (D : D7) (N : NumDatum) (X : Fields) (s : Seam D X) (Pr : Primes X) (W : Wts X Pr.Word N.R) (Ch : Chars X Pr N.R.m) (G : ChGlob X N.R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sg : Set ℕ) (mu : Tup X.F X.E X.K Sg) (cst : LocCst X (rowSG Pr sel mu)) (I : ChIdx X Pr N.R (QE sel (mu : Chr X.F X.E X.K))) (dl : ℂ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (pl : RPl N.R ≃ X.Tau) (u : Pr.Word) (δ : Code N), HypS CY N s W Ch G sel mu cst I dl χ cD pl u δ → ∀ (al : I.β (N.R.m - 2)) (p₀ : ChPt (R := N.R) sel mu u (N.R.m - 2)) (p : ChPt (R := N.R) sel mu u (N.R.m - 2 + 1)) (Y : Set (Sp X.E (N.R.N (N.R.m - 2 + 1)))), SmallDatum (Sall sel mu u) p₀.deco.1.N p.deco.1.N (Pr.T u * (Pr.g 0 * Pr.g 1)) (XiCpl1 Ch sel mu cst I (N.R.m - 2) al p₀ p Y) 1 := by
  first | exact @GlobalTheory.Core.Ht2.DatOneS.smallDatum_xiCpl1_sharp | exact GlobalTheory.Core.Ht2.DatOneS.smallDatum_xiCpl1_sharp | (intros; apply GlobalTheory.Core.Ht2.DatOneS.smallDatum_xiCpl1_sharp <;> assumption)
end _root_.GlobalTheory.T
