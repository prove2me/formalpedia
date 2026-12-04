-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.residue_nat_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:48:21.090267+00:00
-- url     : https://prove2.me/submissions/2828e273-e208-4985-ae2b-8718b6884c02

import Definitions.hex_6e.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.BasicNotions NumberField Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tt : FormsTied D u) (v : (D.mem u).A.vT) (s : ℕ) (hs : ¬ (D.mem u).A.T ∣ s) :
    Tt.atT.res v (s : 𝓞 D.host.E) ≠ 0 := by
  have hT : Nat.Prime (D.mem u).A.T := (D.mem u).A.2
  have hcard : Fintype.card ((D.mem u).A.Fv v) = (D.mem u).A.T := (D.mem u).A.10 v
  have h0 : (((D.mem u).A.T : ℕ) : (D.mem u).A.Fv v) = 0 := by
    rw [← hcard]
    first
      | exact FiniteField.cast_card_eq_zero _
      | exact FiniteField.cast_card_eq_zero
  have hdvd := ringChar.dvd h0
  have hc : ringChar ((D.mem u).A.Fv v) = (D.mem u).A.T := by
    rcases hT.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · exfalso
      haveI : CharP ((D.mem u).A.Fv v) 1 := ringChar.eq_iff.mp h1
      have h2 := (CharP.cast_eq_zero_iff ((D.mem u).A.Fv v) 1 1).mpr (dvd_refl 1)
      rw [Nat.cast_one] at h2
      exact one_ne_zero h2
    · exact h1
  haveI : CharP ((D.mem u).A.Fv v) (D.mem u).A.T := ringChar.eq_iff.mp hc
  rw [map_natCast]
  exact (CharP.cast_eq_zero_iff _ _ s).not.mpr hs
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
