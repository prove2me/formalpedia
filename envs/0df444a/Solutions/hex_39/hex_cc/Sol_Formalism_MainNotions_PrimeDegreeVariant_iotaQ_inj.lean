-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.iotaQ_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:22.784994+00:00
-- url     : https://prove2.me/submissions/aaa2847c-fe5e-4dca-ab78-c42fadeb7b96

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant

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
theorem _root_.solution {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
    (S : RowSide D EE) (μ : D.what₂.Tup) : Function.Injective (S.iotaQ μ) := by
  refine (injective_iff_map_eq_zero (S.iotaQ μ)).mpr fun q hq => ?_
  have hq' : S.iota μ (q : S.Amb μ) = 0 := hq
  have hmem : (q : S.Amb μ) ∈ S.V0 μ ⊓ (S.Usp μ)ᗮ := q.2
  obtain ⟨hV, hperp⟩ := Submodule.mem_inf.mp hmem
  have hU : (q : S.Amb μ) ∈ S.Usp μ := Submodule.mem_inf.mpr ⟨hV, LinearMap.mem_ker.mpr hq'⟩
  have h0 := Submodule.inner_right_of_mem_orthogonal hU hperp
  rw [inner_self_eq_zero] at h0
  exact Submodule.coe_eq_zero.mp h0
end Formalism.MainNotions.PrimeDegreeVariant
