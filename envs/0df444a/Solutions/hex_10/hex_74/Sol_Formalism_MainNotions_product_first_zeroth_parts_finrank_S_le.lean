-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.finrank_S_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:15:03.158133+00:00
-- url     : https://prove2.me/submissions/70ee08f6-beba-4bfc-8725-1d06b3b12baa

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_b4.hex_36.Thm_Formalism_MainNotions_product_first_zeroth_parts_finrank_Vl
import Theorems.hex_d0.hex_34.Thm_Formalism_BasicNotions_D7_intW_dvr
import Theorems.hex_1b.hex_29.Thm_Formalism_BasicNotions_D7_intW_frac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (w : D.what₂.places.Pl) [Module.Free (Ow D w) ((D.fm u).S 0 w)]
    [Module.Finite (Ow D w) ((D.fm u).S 0 w)] :
    Module.finrank (Ow D w) ((D.fm u).S 0 w) ≤ D.duS u := by
  have := D.intW_dvr w
  have := D.intW_frac w
  have : Module.Finite D.what₂.LL (Vl D u 0) := Module.Finite.of_basis ((D.fm u).lat 0).b
  rw [← finrank_Vl, Module.finrank_eq_card_chooseBasisIndex]
  have li : LinearIndependent (Ow D w)
      (fun i => ((Module.Free.chooseBasis (Ow D w) ((D.fm u).S 0 w) i : (D.fm u).S 0 w) : Vl D u 0)) :=
    (Module.Free.chooseBasis (Ow D w) ((D.fm u).S 0 w)).linearIndependent.map' ((D.fm u).S 0 w).subtype
      (Submodule.ker_subtype _)
  exact ((LinearIndependent.iff_fractionRing (Ow D w) D.what₂.LL).mp li).fintype_card_le_finrank
end Formalism.MainNotions.product_first_zeroth_parts
