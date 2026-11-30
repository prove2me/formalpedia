-- Prove2me | solution 1 for Formalism.L2.Host.Frame.emb_eq_of_acts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:17:21.556632+00:00
-- url     : https://prove2.me/submissions/a00d2574-7bc8-4874-b4f2-796b5905256f

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.Frame
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} (T : Frame H)
namespace Formalism.L2.Host.Frame
theorem _root_.solution {g : R.GG} {s : H.EQ →ₐ[ℚ] Qb} (hs : H.ActsAs s g) (x : H.E) :
    H.emb g x = T.ι (s (T.iso x)) := by
  have h1 : s (T.iso x) = T.j (H.gal.symm g x) := hs T.j x
  rw [h1, T.phi0]
  rfl
end Formalism.L2.Host.Frame
