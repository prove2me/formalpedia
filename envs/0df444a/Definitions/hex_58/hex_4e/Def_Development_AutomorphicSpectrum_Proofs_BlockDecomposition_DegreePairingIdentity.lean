-- Prove2me | Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:22.106706+00:00
-- url     : https://prove2.me/theorems/584e4704-a254-500e-acdf-fe2ab9155e2a
-- title:
--   Degree Pairing Identity
-- statement:
--   Definitions and structural lemmas for Degree Pairing Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreePairingIdentity.lean

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
namespace GlobalTheory.CompanionTheory.DegPairingProof
section Global
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def fr (x : GA E n) {κ : Type} (M : Matrix (Fin n) κ E) : Matrix (Fin n) κ (Ad E) :=
  (x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))
def cK (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : ℝ :=
  Fintype.card (InfinitePlace E) * Real.posLog ((n : ℝ) * n)
end Global
end GlobalTheory.CompanionTheory.DegPairingProof
end


