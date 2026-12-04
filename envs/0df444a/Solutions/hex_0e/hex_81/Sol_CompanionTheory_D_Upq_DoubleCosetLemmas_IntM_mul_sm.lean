-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.IntM.mul_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:32.9928+00:00
-- url     : https://prove2.me/submissions/f6511218-e3c3-43e8-9c16-aa3d2d27f57a

import Definitions.hex_92.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_BlockDoubleCosetFunctionsExist
import Definitions.hex_14.hex_8c.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_ExtendedCharacterCongrOfTame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
variable {a b c : Type} [Fintype b] {X : Matrix a b (Cv v)} {Y : Matrix b c (Cv v)}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
namespace IntM
theorem _root_.solution (hX : IntM X) (hY : SmM Y) : SmM (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_lt _ one_ne_zero fun k _ => by
    rw [map_mul]; exact (mul_le_of_le_one_left' (hX i k)).trans_lt (hY k j)
end IntM
end CompanionTheory.D.Upq.DoubleCosetLemmas
