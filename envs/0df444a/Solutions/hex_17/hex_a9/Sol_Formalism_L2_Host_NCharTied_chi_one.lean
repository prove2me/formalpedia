-- Prove2me | solution 1 for Formalism.L2.Host.NCharTied.chi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:30:30.92426+00:00
-- url     : https://prove2.me/submissions/c5d37da3-ec55-4882-823b-2b8571e8c686

import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace Formalism.L2.Host
namespace NCharTied
theorem _root_.solution {D : D7} {C : CharFrame D} {nch : NChoice D} {Tp : TupTied D C nch} (T : NCharTied D C nch Tp)
    (i : D.nd.Loc) (j : Fin D.R.m) (hj : j.1 + 1 = D.nd.j i) :
    IsGalOf D i {w | SplitOut D.nd i w} (D.nd.chi i 1) (Tp.tup (D.nd.mu i) j * C.eta⁻¹)
      (((D.R.t : ℝ) - 1) / 2 + (1 - (D.R.nV : ℝ)) / 2) := by
  intro w hw _ hU B σ hB hσ
  have hπ : (T.e1 (D.naut.tw (D.naut.muC i) D.naut.etaTinv)).1 = Tp.tup (D.nd.mu i) j * C.eta⁻¹ := by
    rw [T.tw, T.muC i j hj, T.etaTinv]
  have hU' : (T.e1 (D.naut.tw (D.naut.muC i) D.naut.etaTinv)).1.UnrAt w := by
    rw [hπ]
    exact hU
  have hunr : D.naut.unr (D.naut.locG (D.naut.tw (D.naut.muC i) D.naut.etaTinv) w) := (T.unr_iff _ w).2 hU'

  have hc := (D.naut.chi_mu i w hw).2 B σ hB hσ
  rw [D.naut.frobEig_tw _ _ hunr, T.frob _ w hU', Multiset.map_singleton, hπ] at hc
  exact (Multiset.singleton_inj.1 hc).symm
end NCharTied
end Formalism.L2.Host
