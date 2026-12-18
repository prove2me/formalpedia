-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatchPow.pow_add_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:48:41.254775+00:00
-- url     : https://prove2.me/submissions/ad2ffa24-3479-4828-ba02-aa417b68bd9f

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Theorems.hex_4f.hex_ef.Thm_GlobalTheory_CompanionTheory_MatchPow_vRes_add
import Theorems.hex_05.hex_17.Thm_GlobalTheory_CompanionTheory_MatchPow_qh_ne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open Formalism.UG (qV)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchPow
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.MatchPow
theorem _root_.solution {w : Pl E} (n a : ℕ) {l l' : Fin (n / 2) → ℤ} (h : Cone l) (h' : Cone l') (s : Finset (Fin (n / 2))) :
    (-qh w) ^ (-vRes n a (l + l') s) = (-qh w) ^ (-vRes n a l s) * (-qh w) ^ (-vRes n a l' s) := by
  rw [vRes_add a h h', neg_add, zpow_add₀ qh_ne]
end GlobalTheory.CompanionTheory.MatchPow
