-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.nchEmbOf_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:32:09.695862+00:00
-- url     : https://prove2.me/submissions/83c43420-380d-4199-b5c2-e6588db34ef2

import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_42.hex_a8.Def_Formalism_SharpRestriction_InertJacobiLevels_ResCharConj
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Definitions.hex_02.hex_7b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraEnt
import Theorems.hex_dd.hex_66.Thm_Formalism_MainNotions_Inhab_embAt_frac
import Theorems.hex_9c.hex_42.Thm_Formalism_MainNotions_Inhab_embAtB_frac
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
open Classical
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) (hLL0 : ∀ x : D.what₂.LL, x ∈ D.LL0) (hc : NTw.TwCover D.ntw) (w : D.what₂.places.Pl)
    (x : D.LL0) (y z : D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w))
    (h : (if (nchEmbOf D hLL0 hc).sd w = true then D.ntw.emb0 ((nchEmbOf D hLL0 hc).twI w)
        else D.ntw.emb0b ((nchEmbOf D hLL0 hc).twI w)) x *
        algebraMap (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w)) (FractionRing (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w))) z =
      algebraMap (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w)) (FractionRing (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w))) y) :
    (nchEmbOf D hLL0 hc).embW w (x : D.what₂.LL) *
        algebraMap (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1) (FractionRing (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1))
          (algebraMap (D.ntw.O ((nchEmbOf D hLL0 hc).twI w)) (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1)
            (algebraMap (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w)) (D.ntw.O ((nchEmbOf D hLL0 hc).twI w)) z)) =
      algebraMap (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1) (FractionRing (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1))
        (algebraMap (D.ntw.O ((nchEmbOf D hLL0 hc).twI w)) (D.ntw.Ok ((nchEmbOf D hLL0 hc).twI w) 1)
          (algebraMap (D.ntw.O0 ((nchEmbOf D hLL0 hc).twI w)) (D.ntw.O ((nchEmbOf D hLL0 hc).twI w)) y)) := by
  by_cases hr : repW D w = w
  · have hs : (nchEmbOf D hLL0 hc).sd w = true := decide_eq_true hr
    have he : (nchEmbOf D hLL0 hc).embW w = embAt D hLL0 ((nchEmbOf D hLL0 hc).twI w) := if_pos hr
    rw [if_pos hs] at h
    rw [he]
    exact embAt_frac D hLL0 _ x y z h
  · have hs : ¬ (nchEmbOf D hLL0 hc).sd w = true := by
      have : (nchEmbOf D hLL0 hc).sd w = false := decide_eq_false hr
      rw [this]; exact Bool.false_ne_true
    have he : (nchEmbOf D hLL0 hc).embW w = embAtB D hLL0 ((nchEmbOf D hLL0 hc).twI w) := if_neg hr
    rw [if_neg hs] at h
    rw [he]
    exact embAtB_frac D hLL0 _ x y z h
end Formalism.MainNotions.Inhab
