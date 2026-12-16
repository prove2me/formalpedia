-- Prove2me | Definitions.hex_50.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstitutedValueAtComplexPointOddBlocks
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstitutedValueAtComplexPointOddBlocks
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:54:23.725192+00:00
-- url     : https://prove2.me/theorems/50daeece-aeb0-5130-8239-a75188fc3d51
-- title:
--   Substituted Value At Complex Point Odd Blocks
-- statement:
--   Definitions and structural lemmas for Substituted Value At Complex Point Odd Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SubstitutedValueAtComplexPointOddBlocks.lean

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_98.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorMatricesAtComplexPointStatement
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TwV.DelA
end GlobalTheory.TwV.DelA
namespace GlobalTheory.TwV.DelA
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
def kOdd {j : ℕ} (hN : RankTie X D j) (d : D.what₂.Tau → Matrix (Fin (D.R.N j)) (Fin (D.R.N (j + 1))) ℂ)
    (f' : D.what₂.Tau → Matrix (Fin (D.R.N (j + 1))) (Fin (D.R.N (j + 1))) ℂ) (τ : D.what₂.Tau) : ℂ :=
  (zT X D pos f' τ).det ^ ((D.R.N j : ℤ) - 1) * sgRev (D.R.N j) * (dfr X D hN d f' τ).det
end GlobalTheory.TwV.DelA
namespace GlobalTheory.TwV.DelA
end GlobalTheory.TwV.DelA


