-- Prove2me | Definitions.hex_e1.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalProductEquivMultiplicityOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalProductEquivMultiplicityOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:03:29.815475+00:00
-- url     : https://prove2.me/theorems/e19334e8-8b05-5ce0-9bf1-1e786252319f
-- title:
--   Canonical Product Equiv Multiplicity One
-- statement:
--   Definitions and structural lemmas for Canonical Product Equiv Multiplicity One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalProductEquivMultiplicityOne.lean

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOfEquiv
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCountStatement
import Definitions.hex_1a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityTransitiveLeStatement
import Definitions.hex_2d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalShuffleCountProductStatement
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open Classical
namespace GlobalTheory.CompanionTheory.GroupCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def blockCl {q : ℕ} (y'' : Fin q → IrrGL k) (hirr : (prodIrr y'' rfl).IsIrreducible) : IrrGL k :=
  IrrGL.of (prodIrr y'' rfl) (isSmooth_prodIrr _ _) hirr
def Inv {h : ℕ} (Γ : Fin h → Segment k) (y : Fin h → IrrGL k) : Prop :=
  ∀ (N : ℕ) (hd : ∑ a, (y a).1 = N), ∃ (g : ℕ) (z : Fin g → IrrGL k) (hz : ∑ b, (z b).1 = N),
    Nonempty ((prodIrr y hd).Equiv (prodIrr z hz)) ∧ ∃ Wb : Fin g → List (IrrGL k),
      (List.ofFn Wb).flatten = (List.ofFn fun i => decWord (Γ i)).flatten ∧
      (∀ b, ∑ a, ((Wb b).get a).1 = (z b).1) ∧
      ∏ b, jmL (Wb b) (z b).rep = ((∏ i, (Finset.univ.filter fun j => j ≤ i ∧ Γ j = Γ i).card : ℕ) : ℕ∞)
end GlobalTheory.CompanionTheory.GroupCount


