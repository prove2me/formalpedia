-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.cut_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:57.656909+00:00
-- url     : https://prove2.me/submissions/7106dafa-f2cc-44d3-ae02-e8d4f506d6e9

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution {G : Type} [Group G] (A : HLat K) (ρ : Representation K G A.V)
    (a b : MonoidAlgebra K G) (M : Submodule (𝓞 K) A.V) :
    cut A ρ (a * b) M ≤ cut A ρ a M := by
  unfold cut cutE
  rw [map_mul]
  refine inf_le_inf_left _ ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨ρ.asAlgebraHom b y, rfl⟩
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
