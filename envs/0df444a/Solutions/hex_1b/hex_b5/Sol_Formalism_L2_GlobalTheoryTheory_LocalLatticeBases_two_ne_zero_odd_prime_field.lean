-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.two_ne_zero_odd_prime_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:23:04.03868+00:00
-- url     : https://prove2.me/submissions/47248480-8cc7-412d-8421-5f1083a3c35a

import Definitions.hex_ba.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleOfSplitAndRoundTrips
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial Filter Topology
open Formalism.UG Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {G : Type} [Field G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p) (h2 : p ≠ 2) :
    (2 : G) ≠ 0 := by
  haveI : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact hp.ne_zero)
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP G p := charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card]; exact hG)
  intro h
  have h' : ((2 : ℕ) : G) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff G p] at h'
  have h3 := Nat.le_of_dvd (by norm_num) h'
  have h4 := hp.two_le
  omega
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
