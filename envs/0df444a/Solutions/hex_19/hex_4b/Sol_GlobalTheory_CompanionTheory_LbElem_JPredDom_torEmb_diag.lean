-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbElem.JPredDom.torEmb_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:55:17.131131+00:00
-- url     : https://prove2.me/submissions/83adee3a-6073-4859-b1d3-9d9454769bcc

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_22.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialOfConjTorus
import Definitions.hex_31.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermEqOneOfMonomialMem
import Definitions.hex_02.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowUnifLeOne
import Definitions.hex_10.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupBasisNhds
import Definitions.hex_70.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsValueSubset
import Theorems.hex_9a.hex_b8.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_tor_offDiag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial GlobalTheory.CompanionTheory.LbElem.MonomialInJ GlobalTheory.CompanionTheory.LbElem.IwahoriLDU
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.JPredDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LbElem.JPredDom
theorem _root_.solution {N : ℕ} (s : Levi k (Bl (ones N))) :
    ((torEmb k N s : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) =
      Matrix.diagonal fun i => ((torEmb k N s : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i i := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h]
    exact tor_offDiag (⟨s, rfl⟩ : torEmb k N s ∈ Tor k N) h
end GlobalTheory.CompanionTheory.LbElem.JPredDom
