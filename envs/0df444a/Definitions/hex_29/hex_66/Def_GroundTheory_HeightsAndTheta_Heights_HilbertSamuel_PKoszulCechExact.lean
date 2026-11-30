-- Prove2me | Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:09.442007+00:00
-- url     : https://prove2.me/theorems/2966cfe6-0a73-5424-a9b1-76601582560d
-- title:
--   PKoszul Cech Exact
-- statement:
--   Definitions and structural lemmas for PKoszul Cech Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechExact.lean

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
namespace KoszulCechExact
section Algebra
variable {L : Type*} [CommRing L] {R : ℕ}
def contr (w : Fin R → L) (F : Finset (Fin R) → L) (J : Finset (Fin R)) : L :=
  ∑ j, if j ∈ J then 0 else (kosSign J j : L) * (w j * F (insert j J))
def wedge (v : Fin R → L) (F : Finset (Fin R) → L) (J : Finset (Fin R)) : L :=
  ∑ j, if j ∈ J then (kosSign (J.erase j) j : L) * (v j * F (J.erase j)) else 0
end Algebra
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)] {V : Ideal (MRingOver S ι)} {R : ℕ}
def coeffs {p n : ℕ} (φ : KosC S ι V R p n) (I : KH.Cell K ι n) :
    Finset (Fin R) → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V) :=
  fun J => if h : J.card = p then φ ⟨J, h⟩ I else 0
def homotopy {n : ℕ} (v : ∀ I : KH.Cell K ι n, Fin R → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V))
    (p : ℕ) (φ : KosC S ι V R p n) : KosC S ι V R (p + 1) n :=
  fun J I => ∑ j : Fin R, if h : j ∈ J.1 then
    ((kosSign (J.1.erase j) j : ℤ) : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)) *
      (v I j * φ ⟨J.1.erase j, by rw [Finset.card_erase_of_mem h, J.2, Nat.add_sub_cancel]⟩ I) else 0
end KoszulCechExact
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


