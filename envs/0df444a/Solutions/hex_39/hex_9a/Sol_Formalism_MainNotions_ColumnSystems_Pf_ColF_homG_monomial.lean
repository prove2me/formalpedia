-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ColF.homG_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:41.038165+00:00
-- url     : https://prove2.me/submissions/a3ce188d-a1bb-46c7-ae5f-44db673708e7

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_70.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SgKSPowP
import Definitions.hex_6b.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_HomGMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.ColF
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2 Formalism.MainNotions.ColumnSystems.Pf.Col Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
variable {O : Type} [CommRing O] [IsDomain O] {N n : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf.ColF
theorem _root_.solution {σ R : Type} [CommRing R] (φ : (σ →₀ ℕ) →+ ℕ) (M : σ →₀ ℕ) (a : R) :
    HomG φ (φ M) (monomial M a : MvPolynomial σ R) := by
  classical
  intro m hm
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this
  rw [this]
end Formalism.MainNotions.ColumnSystems.Pf.ColF
