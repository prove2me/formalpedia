-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.MetricTie.nfAll_lamT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:30.486219+00:00
-- url     : https://prove2.me/submissions/b46d457d-b336-4daf-a3c3-26e4936f0f5d

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
import Definitions.hex_39.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawNormClassSumFock
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Theorems.hex_86.hex_44.Thm_GlobalTheory_Mem_Col2_MetricTie_nfAll_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MetricTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.DivisionValues Matrix
open scoped ComplexOrder
namespace GlobalTheory.Mem.Col2.MetricTie
theorem _root_.solution {R : Ranks} {ι : Type} [Fintype ι] (hc : ι → HCParam R) (j : ℕ) :
    nfAll (GlobalTheory.Mem.Col2.lamT hc j) = nfAll fun τ => Examples₂.lamOf (hc τ) j :=
  nfAll_shift _ _ _ fun _ _ => rfl
end GlobalTheory.Mem.Col2.MetricTie
