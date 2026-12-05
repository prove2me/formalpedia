-- Prove2me | Definitions.hex_d1.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_FromColsSmulApply
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_FromColsSmulApply
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T22:48:55.252962+00:00
-- url     : https://prove2.me/theorems/d133cfdc-dd5b-595a-a2d0-c8178162e81a
-- title:
--   From Cols Smul Apply
-- statement:
--   Definitions and structural lemmas for From Cols Smul Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/FromColsSmulApply.lean

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_83.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBoundFiniteInfiniteStatement
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
namespace PositivityTheory.Rg.Rsw.L.LMuId
variable {D : D7} {a b r t n : ℕ}
scoped instance borelMx (m n : ℕ) : BorelSpace (Mx D m n) := ⟨rfl⟩
scoped instance scMx (m n : ℕ) : SecondCountableTopology (Mx D m n) := (GlobalTheory.MixModel.lattice_Mx D m n).2.2.1
end PositivityTheory.Rg.Rsw.L.LMuId
end


