-- Prove2me | solution 1 for Formalism.L2.Host.delta_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:23:01.019901+00:00
-- url     : https://prove2.me/submissions/bd4d4940-dbb2-4799-9026-121d1fd44067

import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_bc.hex_e0.Def_Formalism_LocalToGlobal_UnitaryNorms_CharGal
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
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace Formalism.L2.Host
theorem _root_.solution (D : D7) (a : D.nd.Loc) (σ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om) (x x' : D.LL0)
    (hx' : (x' : D.what₂.LL) = star (x : D.what₂.LL))
    (h : algebraMap (D.ntw.O0 (D.ntw.twOf a)) (FractionRing (D.ntw.O0 (D.ntw.twOf a)))
      ((D.ntw.delta (D.ntw.twOf a) σ : (D.ntw.O0 (D.ntw.twOf a))ˣ) : D.ntw.O0 (D.ntw.twOf a)) = D.ntw.emb0 (D.ntw.twOf a) x) :
    toC D a (D.ntw.twist₂ a ((D.ntw.delta (D.ntw.twOf a) σ : (D.ntw.O0 (D.ntw.twOf a))ˣ) : D.ntw.O0 (D.ntw.twOf a))) =
      if D.ntw.twSide a then D.what₂.embLL (x : D.what₂.LL) else D.what₂.embLL (x' : D.what₂.LL) := by
  by_cases hs : D.ntw.twSide a = true
  · rw [if_pos hs]
    have he := D.ntw.twO_emb a x _ (by rw [if_pos hs]; exact h)
    exact (congrArg (fun t => D.naut.iotaQC a (D.naut.iotaQ a t)) he.symm).trans (D.naut.iota_LL a x)
  · rw [if_neg hs]

    have he := D.ntw.twO_emb a x' _ (by
      rw [if_neg hs, h]
      exact (D.ntw.restX_coefficientEmbedding_conj _ x' x (by rw [hx', star_star])).symm)
    exact (congrArg (fun t => D.naut.iotaQC a (D.naut.iotaQ a t)) he.symm).trans (D.naut.iota_LL a x')
end Formalism.L2.Host
