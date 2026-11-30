-- Prove2me | Definitions.hex_32.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
-- name    : Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ValLeOneOfLc
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:34.858932+00:00
-- url     : https://prove2.me/theorems/32f1d49b-6fbc-545e-aaf9-f73ad20051ad
-- title:
--   Val Le One Of Lc
-- statement:
--   Definitions and structural lemmas for Val Le One Of Lc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PointAveraging/MinkowskiBalls/ValLeOneOfLc.lean

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_e9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormNormSqLeReMulReStatement
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Tls2.Ming3 GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel
noncomputable section
namespace PositivityTheory.Rg.Ming.CoreX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Mat
variable {n r j : ℕ}
def Lc (hjr : j ≤ r) (c : kˣ) (x : Matrix (Fin n) (Fin r) k) : Prop :=
  ∀ i (a : Fin j), valuation k (x i (Fin.castLE hjr a) - idem k r n j i (Fin.castLE hjr a)) ≤ valuation k (c : k)
def Mr (j : ℕ) (w c : k) (L : 𝓀[k] → 𝒪[k]) (ρ : Fin j → {l : Fin r // j ≤ l.val} → 𝓀[k]) :
    Matrix (Fin r) (Fin r) k :=
  Matrix.of fun l l' => if h' : l'.val < j then (if l = l' then 1 else 0)
    else w * ((if h : l.val < j then c * (L (ρ ⟨l.val, h⟩ ⟨l', not_lt.1 h'⟩) : k) else 0) +
      if l = l' then 1 else 0)
end Mat
end PositivityTheory.Rg.Ming.CoreX
namespace PositivityTheory.Rg.Ming
end PositivityTheory.Rg.Ming


