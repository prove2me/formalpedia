-- Prove2me | Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:34:14.585054+00:00
-- url     : https://prove2.me/theorems/d2fdab38-bc7f-4311-b61f-53b737c5bfbc
-- title:
--   Degree Bounded Of Basis
-- statement:
--   Definitions and structural lemmas for Degree Bounded Of Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
namespace GlobalTheory.CompanionTheory.DegBound
section Adelic
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
def intAd (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] : Set (Ad E) :=
  {a | ∀ w : HeightOneSpectrum (𝓞 E), ‖cW w a‖ ≤ 1}
def intGA (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) : Set (GA E n) :=
  {u | (∀ i j, u.val i j ∈ intAd E) ∧ ∀ i j, (u⁻¹ : GA E n).val i j ∈ intAd E}
end Adelic
end GlobalTheory.CompanionTheory.DegBound
end


