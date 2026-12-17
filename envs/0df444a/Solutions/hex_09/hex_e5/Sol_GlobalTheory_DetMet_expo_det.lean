-- Prove2me | solution 1 for GlobalTheory.DetMet.expo_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:46:24.922774+00:00
-- url     : https://prove2.me/submissions/738e3343-cf69-4e13-a95c-cc9bf50273ad

import Mathlib
import Definitions.hex_c9.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightWeightRootChange
import Definitions.hex_9a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfDetSymSubLe
import Definitions.hex_21.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierRatioLocalNorm
import Definitions.hex_d2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeightOffBoundaryDecomposition
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_02.hex_56.Thm_GlobalTheory_Mean4O_expo_rootSym
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_1c.hex_2a.Thm_GlobalTheory_OmCx_expo_finset_sum
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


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
open NumberField Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Cartier CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped Classical
open GlobalTheory GlobalTheory.DetMet
namespace GlobalTheory.DetMet
theorem _root_.solution {D : D7} (O : Setup D) (a : ℕ → Bool) (R : Option ℝ) (τ : D.what₂.Tau) :
    expo O.S.Dw (detSym O.S.Dw a R (DV.tauEmb D τ)) = ∑ i : Fin O.N, O.ex (τ, i) := by
  unfold detSym
  rw [OmCx.expo_finset_sum, O.S.rank_eq, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => expo_rootSym _ _ _ _ _
end GlobalTheory.DetMet
