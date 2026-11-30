-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.normSq_det_first_block_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:05:12.786199+00:00
-- url     : https://prove2.me/submissions/a62c60ec-6719-4459-82c5-56ee82b0cc3c

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (h0 : RowsExistSmall X) : 0 < D.what₂.D0 := by
  by_contra hD
  have hD0 : D.what₂.D0 = 0 := by omega
  haveI : IsEmpty (Fin D.what₂.D0) := by
    rw [hD0]
    infer_instance
  haveI hsub : Subsingleton D.what₂.EE0 := D.what₂.onb0.toBasis.repr.toEquiv.subsingleton
  haveI hempty : IsEmpty X.s.RR.ι := by
    constructor
    intro i
    exact X.s.jEE_basis.1.ne_zero i (Subsingleton.elim _ _)
  haveI hV : Subsingleton X.s.RR.V := X.s.RR.b.repr.toEquiv.subsingleton
  have hr : X.principalHermitianLattice.rank = 0 := by
    unfold HLat.rank Formalism.HN.rkK BaseLevelRowSide.principalHermitianLattice
    exact Module.finrank_zero_of_subsingleton
  unfold RowsExistSmall at h0
  omega
end Formalism.MainNotions.PrimeDegreeVariant
