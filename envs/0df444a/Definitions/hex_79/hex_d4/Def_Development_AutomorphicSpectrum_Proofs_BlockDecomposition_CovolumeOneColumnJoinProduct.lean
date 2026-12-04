-- Prove2me | Definitions.hex_79.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovolumeOneColumnJoinProduct
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovolumeOneColumnJoinProduct
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:50:44.698236+00:00
-- url     : https://prove2.me/theorems/79d4f087-753e-5c0b-8a75-77a8b4519215
-- title:
--   Covolume One Column Join Product
-- statement:
--   Definitions and structural lemmas for Covolume One Column Join Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CovolumeOneColumnJoinProduct.lean

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Theorems.hex_18.hex_9b.Thm_GlobalTheory_CompanionTheory_EisUnfold_colJoin_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.EisUnfold.ProdCovol
open scoped Pointwise
variable {D : D7} {m r s : ℕ}
def joinAdd (D : D7) (m r s : ℕ) : Mx D m r × Mx D m s ≃+ Mx D m (r + s) :=
  { joinEquiv with map_add' := fun a b => colJoin_add a.1 b.1 a.2 b.2 }
end GlobalTheory.CompanionTheory.EisUnfold.ProdCovol
end


