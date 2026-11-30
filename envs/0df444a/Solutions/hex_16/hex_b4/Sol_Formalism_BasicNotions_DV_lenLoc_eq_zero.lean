-- Prove2me | solution 1 for Formalism.BasicNotions.DV.lenLoc_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:53:32.807078+00:00
-- url     : https://prove2.me/submissions/f6139256-93a9-43ce-bcb0-435fb6a8d9db

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
namespace Formalism.BasicNotions
namespace DV
theorem _root_.solution {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V) (h : DV.LocLe w 0 B A) :
    DV.lenLoc w A B = 0 := by
  unfold DV.lenLoc
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  intro m
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ m
  obtain ⟨s, hs, hsx⟩ := h x.1 x.2
  rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hsx
  refine ⟨s, hs, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hsx
end DV
end Formalism.BasicNotions
