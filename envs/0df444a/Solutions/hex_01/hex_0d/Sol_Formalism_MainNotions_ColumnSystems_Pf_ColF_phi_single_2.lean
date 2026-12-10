-- Prove2me | solution 2 for Formalism.MainNotions.ColumnSystems.Pf.ColF.phi_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:06:45.957485+00:00
-- url     : https://prove2.me/submissions/6e8ca43b-9b79-4bc1-bd4e-97df8cc91031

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
namespace Formalism.MainNotions.ColumnSystems.Pf.ColF
theorem _root_.solution {σ : Type} (φ : (σ →₀ ℕ) →+ ℕ) (v : σ) (e : ℕ) :
    φ (Finsupp.single v e) = e * φ (Finsupp.single v 1) := by
  have : Finsupp.single v e = e • Finsupp.single v 1 := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [this, map_nsmul, smul_eq_mul]
end Formalism.MainNotions.ColumnSystems.Pf.ColF
