-- Prove2me | solution 1 for GlobalTheory.HolDict.IntoCusp.bchar_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:24.059422+00:00
-- url     : https://prove2.me/submissions/37650558-33c1-4622-a921-214338813e60

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_c9.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProductStatement
import Definitions.hex_e0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSectionStatement
import Definitions.hex_93.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosedStatement
import Definitions.hex_6e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransvectionSubgroupCocompactHaarFundamentalDomaStatement
import Definitions.hex_55.hex_fd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FjFlow
import Definitions.hex_ac.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CompactEntryBounds
import Definitions.hex_bb.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolomorphicCuspFormOfAdelicConstantTermsZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.IntoCusp
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.HolDict.IntoCusp
theorem _root_.solution (X : Data E r) (la : Wt X.Ψ r) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) : bchar la b ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun τ _ => Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ ?_
  have h := (hb τ).1
  rw [Matrix.det_of_upperTriangular (M := mat b τ) (fun a c h => (hb τ).2 a c h)] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ _)
end GlobalTheory.HolDict.IntoCusp
