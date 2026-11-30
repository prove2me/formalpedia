-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.iSup_preimage_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:04:47.908267+00:00
-- url     : https://prove2.me/submissions/f86bdbc6-5b7d-45f3-8b0e-deac2f63bd26

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_60.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenEvalSurjectiveStatement
import Definitions.hex_cd.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpensCoverOfFiniteStatement
import Definitions.hex_c9.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineOpenFiniteTypeStatement
import Definitions.hex_b5.hex_dc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsAffineOpenPreimage
import Theorems.hex_a4.hex_e9.Thm_GlobalTheory_T_basic_opens_cover_of_finite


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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ} (i : X ⟶ PSpace K N)
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {m e : ℕ} (he : 0 < e) (y : Fin m → MvPolynomial (Fin (N + 1)) K)
    (hy : ∀ k, (y k).IsHomogeneous e)
    (hfin : Module.Finite (Algebra.adjoin K (Set.range fun k => Ideal.Quotient.mk (homIdeal i) (y k)))
      (MvPolynomial (Fin (N + 1)) K ⧸ homIdeal i)) :
    ⨆ k, i ⁻¹ᵁ Proj.basicOpen (grK K N) (y k) = ⊤ := by
  first
    | exact GlobalTheory.T.basic_opens_cover_of_finite ..
    | (intros; apply GlobalTheory.T.basic_opens_cover_of_finite <;> assumption)
end CrystallineSemistableComparison.Pb
